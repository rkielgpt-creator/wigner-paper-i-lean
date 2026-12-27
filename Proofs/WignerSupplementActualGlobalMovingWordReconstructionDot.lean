module
public import WignerSupplementActualCompactAugmentedDecoderDot
public import WignerSupplementGeneralCompactVectorExtensionDot

@[expose] public section

/-! Actual ambient moving word maps on their true compact
time-by-parameter set. A smooth extension preserves both actual
partial derivative germs, and an actual compact original-group
image provides the continuous decoder. No ambient inverse map
or its conditioning is used in either derivative. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV WignerPaperISteinStreet Set Filter Matrix
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d n : ℕ} {I : Type*} [Fintype I]
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin n) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ a : G,q (a:Mat d)=a)

include hq in
/-- Exact actual local motion map Q(s,p)=h(s)word(p), extended
globally to C¹ only after choosing its genuine compact domain.
On the entire time interval and compact parameter set its value
and both partial derivatives are exactly the original ones. -/
theorem paperActualMovingWord_globalC1_reconstruction_dot
    (L : List I) (Z : I→ℝ→Mat d) (h : ℝ→Mat d)
    (K : Set (I→ℝ)) (hK : IsCompact K)
    (U : Set ℝ) (W : Set (I→ℝ)) (hU : IsOpen U) (hWopen : IsOpen W)
    (htime : Icc (0:ℝ) 1⊆U) (hKW : K⊆W)
    (hh : ∀ t∈U,AnalyticAt ℝ h t)
    (hZ : ∀ p∈W,∀ i∈L,AnalyticAt ℝ (Z i) (p i))
    (hhu : ∀ t∈Icc (0:ℝ) 1,IsUnit (h t))
    (hhd : ∀ t∈Icc (0:ℝ) 1,paperMatrixLeftBodyDot h t∈G)
    (hzu : ∀ p∈K,∀ i∈L,IsUnit (Z i (p i)))
    (hzd : ∀ p∈K,∀ i∈L,paperMatrixRightBodyDot (Z i) (p i)∈G)
    (hpres : ∀ p∈K,∀ i∈L,∀ w∈G,Z i (p i)*w*(Z i (p i))⁻¹∈G) :
    ∃ Q : ℝ→(I→ℝ)→Mat d,
      ContDiff ℝ 1 (Function.uncurry Q) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ p∈K,Q t p=h t*paperActualMatrixWordDot L Z p) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ p∈K,
        HasDerivAt (fun s=>Q s p)
          (paperActualMovingWordReconstructionDot G b (h t) (paperActualMatrixWordDot L Z p)
            (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h t))) t) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ p∈K,∀ v : I→ℝ,
        fderiv ℝ (Q t) p v=
          paperActualMovingWordReconstructionDot G b (h t) (paperActualMatrixWordDot L Z p)
            (paperActualMatrixWordRightColumnsDot G b q L Z p v)) := by
  let C : Set (ℝ×(I→ℝ)) := Icc (0:ℝ) 1 ×ˢ K
  let O : Set (ℝ×(I→ℝ)) := U ×ˢ W
  let F : ℝ×(I→ℝ)→Mat d := fun a=>h a.1*paperActualMatrixWordDot L Z a.2
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hCO : C⊆O := fun _ ha=>⟨htime ha.1,hKW ha.2⟩
  have hO : IsOpen O := hU.prod hWopen
  have hF : ContDiffOn ℝ 1 F O := by
    intro a ha
    have hA : AnalyticAt ℝ F a :=
      ((hh a.1 ha.1).comp analyticAt_fst).mul
        ((paperActualMatrixWord_analyticAt_dot L Z a.2 (hZ a.2 ha.2)).comp analyticAt_snd)
    exact hA.contDiffAt.contDiffWithinAt
  obtain ⟨F',hF',hGerm,hValue,_⟩ := generalCompactLocalContDiffOne_extend_dot C O hC hO hCO F hF
  let Q : ℝ→(I→ℝ)→Mat d := fun t p=>F' (t,p)
  refine ⟨Q,hF',fun t ht p hp=>hValue (t,p) ⟨ht,hp⟩,?_,?_⟩
  · intro t ht p hp
    have hTime : Tendsto (fun s : ℝ=>(s,p)) (𝓝 t) (𝓝 (t,p)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hLine : (fun s=>Q s p)=ᶠ[𝓝 t](fun s=>h s*paperActualMatrixWordDot L Z p) :=
      (hGerm (t,p) ⟨ht,hp⟩).comp_tendsto hTime
    have hRec := paperActualMovingWord_derivative_reconstruction_dot G b q hq
      L Z h t p (0:I→ℝ) (hh t (htime ht)).differentiableAt (hhu t ht) (hhd t ht)
      (hZ p (hKW hp)) (hzu p hp) (hzd p hp) (hpres p hp)
    have hLocal : AnalyticAt ℝ (fun s=>h s*paperActualMatrixWordDot L Z p) t :=
      (hh t (htime ht)).mul analyticAt_const
    have hDer := hLocal.differentiableAt.hasDerivAt
    rw [← hRec.1]
    exact hDer.congr_of_eventuallyEq hLine
  · intro t ht p hp v
    have hParam : Tendsto (fun x : I→ℝ=>(t,x)) (𝓝 p) (𝓝 (t,p)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hLine : Q t=ᶠ[𝓝 p](fun x=>h t*paperActualMatrixWordDot L Z x) :=
      (hGerm (t,p) ⟨ht,hp⟩).comp_tendsto hParam
    have hRec := paperActualMovingWord_derivative_reconstruction_dot G b q hq
      L Z h t p v (hh t (htime ht)).differentiableAt (hhu t ht) (hhd t ht)
      (hZ p (hKW hp)) (hzu p hp) (hzd p hp) (hpres p hp)
    rw [hLine.fderiv_eq,hRec.2]

omit [Fintype I] in
/-- Restrict the genuine compact decoder to the two actual
endpoints of the globally extended motion. The compact decoding
construction does not need the extension to take values in the
group away from the physical time-by-parameter set. -/
theorem paperActualAugmentedMovingWord_endpoint_decoder_dot {e : ℕ} {H : Type*}
    [Group H] [TopologicalSpace H] (ρ : H→*Mat e) (hρ : Continuous ρ)
    (hInjective : Function.Injective ρ)
    (K : Set (I→ℝ)) (hK : IsCompact K)
    (a : ℝ×(I→ℝ)→H×(ℝ×ℝ)) (ha : ContinuousOn a (Icc (0:ℝ) 1 ×ˢ K))
    (Q : ℝ→(I→ℝ)→Mat (e+2))
    (hQ : ∀ t∈Icc (0:ℝ) 1,∀ p∈K,Q t p=paperCentralAugmentedRepresentationDot ρ (a (t,p))) :
    ∃ decode : Mat (e+2)→H×(ℝ×ℝ),
      ContinuousOn decode ((Q 0) '' K ∪ (Q 1) '' K) ∧
      (∀ p∈K,decode (Q 0 p)=a (0,p)) ∧
      (∀ p∈K,decode (Q 1 p)=a (1,p)) := by
  let C : Set (ℝ×(I→ℝ)) := Icc (0:ℝ) 1 ×ˢ K
  obtain ⟨decode,hDecode,hLeft⟩ := paperActualCentralAugmented_parameter_decoder_dot
    ρ hρ hInjective C (isCompact_Icc.prod hK) a ha (Function.uncurry Q)
    (fun x hx=>hQ x.1 hx.1 x.2 hx.2)
  have hZero : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hOne : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hSub : (Q 0) '' K ∪ (Q 1) '' K⊆(Function.uncurry Q) '' C := by
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨p,hp,rfl⟩ := hx
      exact ⟨(0,p),⟨hZero,hp⟩,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := hx
      exact ⟨(1,p),⟨hOne,hp⟩,rfl⟩
  exact ⟨decode,hDecode.mono hSub,fun p hp=>hLeft (0,p) ⟨hZero,hp⟩,
    fun p hp=>hLeft (1,p) ⟨hOne,hp⟩⟩

#print axioms paperActualMovingWord_globalC1_reconstruction_dot
#print axioms paperActualAugmentedMovingWord_endpoint_decoder_dot
end Flandrin.Graph
