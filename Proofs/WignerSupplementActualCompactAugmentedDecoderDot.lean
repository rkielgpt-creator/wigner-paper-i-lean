module
public import WignerSupplementActualMatrixCentralAugmentationDot
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! A genuine decoder on a compact image of a continuous injective
matrix realization. The entire represented subgroup need not be
closed. Outside the compact image the decoder is arbitrary. In the
central augmentation both original central coordinates are recovered,
and continuity is in the actual original group topology. -/
noncomputable section
namespace WignerPaperISteinStreet
open Set Topology

theorem compactContinuousInjective_decoder_dot {A Z : Type*}
    [TopologicalSpace A] [TopologicalSpace Z] [T2Space Z]
    (K : Set A) (hK : IsCompact K) (f : A→Z)
    (hf : ContinuousOn f K) (hi : Set.InjOn f K) (fallback : A) :
    ∃ decode : Z→A,ContinuousOn decode (f '' K) ∧ ∀ a∈K,decode (f a)=a := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f' : K→(f '' K) := fun x=>⟨f x,⟨x,x.property,rfl⟩⟩
  have hBij : Function.Bijective f' := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hi x.property y.property (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx,hxy⟩ := y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let e : K≃(f '' K) := Equiv.ofBijective f' hBij
  have he : Continuous e := by
    change Continuous f'
    exact hf.domRestrict.codRestrict (s := f '' K) (fun x => ⟨x,x.property,rfl⟩)
  have hinv : Continuous e.symm := he.continuous_symm_of_equiv_compact_to_t2
  let decode : Z→A := fun z=>if hz : z∈f '' K then (e.symm ⟨z,hz⟩ : A) else fallback
  refine ⟨decode,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : (f '' K).domRestrict decode = fun z : (f '' K)=>(e.symm z : A) := by
      funext z
      change decode z=(e.symm z : A)
      simp only [decode,dite_eq_left z.property]
    rw [hEq]
    exact continuous_subtypeVal.comp hinv
  · intro x hx
    let y : f '' K := ⟨f x,⟨x,hx,rfl⟩⟩
    have hy : y=e ⟨x,hx⟩ := rfl
    change decode (f x)=x
    unfold decode
    rw [dite_eq_left (show f x ∈ f '' K from y.property)]
    change (e.symm y : A)=x
    rw [hy,Equiv.symm_apply_apply]

/-- The endpoint decoder is continuous on the actual compact-image
subset, not merely on an abstract ambient matrix group. -/
theorem compactContinuousInjective_parameter_decoder_dot {A Z E : Type*}
    [TopologicalSpace A] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace E]
    (K : Set E) (hK : IsCompact K) (a : E→A) (ha : ContinuousOn a K)
    (f : A→Z) (hf : Continuous f) (hi : Function.Injective f) (fallback : A)
    (Q : E→Z) (hQ : ∀ x∈K,Q x=f (a x)) :
    ∃ decode : Z→A,ContinuousOn decode (Q '' K) ∧ ∀ x∈K,decode (Q x)=a x := by
  obtain ⟨decode,hdec,hleft⟩ := compactContinuousInjective_decoder_dot
    (a '' K) (hK.image_of_continuousOn ha) f hf.continuousOn hi.injOn fallback
  have hsub : Q '' K⊆f '' (a '' K) := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨a x,⟨x,hx,rfl⟩,(hQ x hx).symm⟩
  exact ⟨decode,hdec.mono hsub,fun x hx=>by rw [hQ x hx]; exact hleft _ ⟨x,hx,rfl⟩⟩

#print axioms compactContinuousInjective_decoder_dot
#print axioms compactContinuousInjective_parameter_decoder_dot
end WignerPaperISteinStreet

namespace Flandrin.Graph
open Set Matrix Wigner.SupplementPV WignerPaperISteinStreet
open scoped Matrix.Norms.Operator

variable {d : ℕ} {G : Type*} [Group G]

/-- The concrete faithful matrix representation with both independent
additive coordinates. A faithful matrix representation is a genuine
hypothesis here, not a claim about every analytic Lie group. -/
def paperCentralAugmentedRepresentationDot (ρ : G→*Mat d) (z : G×(ℝ×ℝ)) : Mat (d+2) :=
  paperCentralAugmentMatrixDot (ρ z.1) z.2.1 z.2.2

theorem paperCentralAugmentedRepresentation_mul_dot (ρ : G→*Mat d) (a b : G×(ℝ×ℝ)) :
    paperCentralAugmentedRepresentationDot ρ (a.1*b.1,a.2+b.2)=
      paperCentralAugmentedRepresentationDot ρ a*paperCentralAugmentedRepresentationDot ρ b := by
  simp only [paperCentralAugmentedRepresentationDot,map_mul,Prod.fst_add,Prod.snd_add,
    paperCentralAugmentMatrix_mul_dot]

theorem paperCentralAugmentedRepresentation_one_dot (ρ : G→*Mat d) :
    paperCentralAugmentedRepresentationDot ρ (1,0)=1 := by
  simp only [paperCentralAugmentedRepresentationDot,map_one,Prod.fst_zero,Prod.snd_zero,
    paperCentralAugmentMatrix_one_dot]

theorem paperCentralAugmentedRepresentation_inv_dot (ρ : G→*Mat d) (a : G×(ℝ×ℝ)) :
    IsUnit (paperCentralAugmentedRepresentationDot ρ a) ∧
      (paperCentralAugmentedRepresentationDot ρ a)⁻¹=
        paperCentralAugmentedRepresentationDot ρ (a.1⁻¹,-a.2) := by
  let U : (Mat d)ˣ := ⟨ρ a.1,ρ a.1⁻¹,by rw [←map_mul,mul_inv_cancel,map_one],
    by rw [←map_mul,inv_mul_cancel,map_one]⟩
  have hInv : (ρ a.1)⁻¹=ρ a.1⁻¹ := by
    change (↑U:Mat d)⁻¹=↑U⁻¹
    rw [Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]
  obtain ⟨hu,hi⟩ := paperCentralAugmentMatrix_inverse_dot (ρ a.1) a.2.1 a.2.2 U.isUnit
  exact ⟨hu,by simpa only [paperCentralAugmentedRepresentationDot,hInv,Prod.fst_neg,Prod.snd_neg] using hi⟩

theorem paperCentralAugmentedRepresentation_injective_dot (ρ : G→*Mat d)
    (hρ : Function.Injective ρ) : Function.Injective (paperCentralAugmentedRepresentationDot ρ) := by
  intro a b h
  change paperCentralAugmentMatrixDot (ρ a.1) a.2.1 a.2.2 =
    paperCentralAugmentMatrixDot (ρ b.1) b.2.1 b.2.2 at h
  have hc := congrArg (paperCentralAugmentCoordinatesDot (d:=d)) h
  rw [paperCentralAugmentCoordinates_eq_dot,paperCentralAugmentCoordinates_eq_dot] at hc
  have hBlocks := (Matrix.reindexAlgEquiv ℝ ℝ (paperAugmentationIndexEquivDot d)).injective h
  have hMain := (Matrix.fromBlocks_inj.mp hBlocks).1
  exact Prod.ext (hρ hMain) (by simpa only [Prod.eta] using hc)

variable [TopologicalSpace G]

theorem paperCentralAugmentedRepresentation_continuous_dot (ρ : G→*Mat d)
    (hρ : Continuous ρ) : Continuous (paperCentralAugmentedRepresentationDot ρ) := by
  let L := (paperCentralAugmentBlockLinearDot d).toContinuousLinearMap
  have hCenter : Continuous (fun a : G×(ℝ×ℝ)=>paperCentralPlaneMatrixDot a.2.1 a.2.2) := by
    exact (continuous_const.add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const)
  exact L.continuous.comp ((hρ.comp continuous_fst).prodMk hCenter)

/-- Actual compact endpoint decoder for the represented group plus its
two independent real shifts. No uniform inverse of the representation
and no ambient rank assertion is used. -/
theorem paperActualCentralAugmented_parameter_decoder_dot {E : Type*} [TopologicalSpace E]
    (ρ : G→*Mat d) (hρ : Continuous ρ) (hInjective : Function.Injective ρ)
    (K : Set E) (hK : IsCompact K) (a : E→G×(ℝ×ℝ)) (ha : ContinuousOn a K)
    (Q : E→Mat (d+2)) (hQ : ∀ x∈K,Q x=paperCentralAugmentedRepresentationDot ρ (a x)) :
    ∃ decode : Mat (d+2)→G×(ℝ×ℝ),ContinuousOn decode (Q '' K) ∧
      ∀ x∈K,decode (Q x)=a x :=
  compactContinuousInjective_parameter_decoder_dot K hK a ha
    (paperCentralAugmentedRepresentationDot ρ) (paperCentralAugmentedRepresentation_continuous_dot ρ hρ)
    (paperCentralAugmentedRepresentation_injective_dot ρ hInjective) (1,0) Q hQ

#print axioms paperCentralAugmentedRepresentation_mul_dot
#print axioms paperCentralAugmentedRepresentation_one_dot
#print axioms paperCentralAugmentedRepresentation_inv_dot
#print axioms paperCentralAugmentedRepresentation_injective_dot
#print axioms paperCentralAugmentedRepresentation_continuous_dot
#print axioms paperActualCentralAugmented_parameter_decoder_dot
end Flandrin.Graph
