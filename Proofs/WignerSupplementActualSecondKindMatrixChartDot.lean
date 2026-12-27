module
public import WignerSupplementActualBasisExpProductDot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A genuine local second-kind analytic matrix chart of any
generated Lie subalgebra, with an ambient complement factor.
The full ambient chart is constructed only to apply the local
inverse theorem; complement rigidity makes actual curves with
body in the Lie subalgebra have zero complement. The radius is
for a fixed basis, not a uniform radius over scaled frames. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperBasisExpProductLinearJacDot {d : ℕ} {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : List I)
    (z : I → Mat d) (a : I → E →L[ℝ] ℝ) : E →L[ℝ] Mat d :=
  (s.map (fun i => (a i).smulRight (z i))).sum

/-- Derivative at zero of the actual ordered exponential
product with linear coordinates: the sum of the literal
generator derivatives, since every factor at zero is 1. -/
theorem paperBasisExpProduct_linear_hasFDerivAt_zero_dot {d : ℕ} {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : List I) (z : I → Mat d) (a : I → E →L[ℝ] ℝ) :
    HasFDerivAt (fun u => paperBasisExpProductDot s z (fun i => a i u))
      (paperBasisExpProductLinearJacDot s z a) 0 := by
  induction s with
  | nil => exact hasFDerivAt_const _ _
  | cons i s ih =>
    have hExp : HasFDerivAt exp (ContinuousLinearMap.id ℝ (Mat d))
        ((a i).smulRight (z i) 0) := by
      simpa only [map_zero] using!
        (hasFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=Mat d))
    have hH : HasFDerivAt (fun u => exp (a i u • z i)) ((a i).smulRight (z i)) 0 := by
      simpa only [Function.comp_def,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_comp]
        using hExp.comp 0 ((a i).smulRight (z i)).hasFDerivAt
    have hH₀ : exp (a i 0 • z i) = 1 := by simp
    have hT₀ : paperBasisExpProductDot s z (fun j => a j 0) = 1 := by
      simpa only [map_zero] using paperBasisExpProduct_zero_dot s z
    have hprod := hH.mul' ih
    refine hprod.congr_fderiv ?_
    rw [hH₀, hT₀]
    apply ContinuousLinearMap.ext
    intro x
    change 1 * (paperBasisExpProductLinearJacDot s z a x) + ((a i).smulRight (z i) x) * 1 =
      (a i).smulRight (z i) x + (paperBasisExpProductLinearJacDot s z a x)
    rw [one_mul, mul_one, add_comm]

def paperGeneratedChartCoordDot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (i : Fin m) : Mat d →L[ℝ] ℝ :=
  ((b.coord i).comp q).toContinuousLinearMap

@[simp] theorem paperGeneratedChartCoord_apply_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (i : Fin m) (x : Mat d) :
    paperGeneratedChartCoordDot G b q i x = b.repr (q x) i := rfl

def paperGeneratedChartEmbedDot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) : Mat d →L[ℝ] Mat d :=
  (G.toSubmodule.subtype.comp q).toContinuousLinearMap

@[simp] theorem paperGeneratedChartEmbed_apply_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) (x : Mat d) : paperGeneratedChartEmbedDot G q x = (q x:Mat d) := rfl

def paperGeneratedChartComplementDot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) : Mat d →L[ℝ] Mat d :=
  ContinuousLinearMap.id ℝ (Mat d)-paperGeneratedChartEmbedDot G q

@[simp] theorem paperGeneratedChartComplement_apply_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) (x : Mat d) :
    paperGeneratedChartComplementDot G q x = x-(q x:Mat d) := rfl

theorem paperGeneratedChartComplement_kills_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) (hq : ∀ x : G,q (x:Mat d)=x) (x : Mat d) (hx : x∈G) :
    paperGeneratedChartComplementDot G q x = 0 := by
  let v : G := ⟨x,hx⟩
  rw [paperGeneratedChartComplement_apply_dot,show q x=v from hq v]
  exact sub_self x

theorem paperGeneratedChartComplement_idempotent_dot {d : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (q : Mat d →ₗ[ℝ] G) (hq : ∀ x : G,q (x:Mat d)=x) (x : Mat d) :
    paperGeneratedChartComplementDot G q (paperGeneratedChartComplementDot G q x) =
      paperGeneratedChartComplementDot G q x := by
  have he : q (paperGeneratedChartComplementDot G q x) = 0 := by
    rw [paperGeneratedChartComplement_apply_dot,map_sub,hq,sub_self]
  rw [paperGeneratedChartComplement_apply_dot G q (paperGeneratedChartComplementDot G q x),
    he,show ((0:G):Mat d)=0 from rfl,sub_zero]

/-- Actual second-kind factor using the generated subalgebra
basis and the fixed retraction. -/
def paperGeneratedBasisFactorDot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (x : Mat d) : Mat d :=
  paperBasisExpProductDot (List.finRange m) (fun i => (b i:Mat d))
    (fun i => paperGeneratedChartCoordDot G b q i x)

theorem paperGeneratedBasisFactor_zero_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    paperGeneratedBasisFactorDot G b q 0 = 1 := by
  simpa only [paperGeneratedBasisFactorDot,map_zero] using
    paperBasisExpProduct_zero_dot (List.finRange m) (fun i => (b i:Mat d))

theorem paperGeneratedBasisFactor_analytic_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (x : Mat d) :
    AnalyticAt ℝ (paperGeneratedBasisFactorDot G b q) x :=
  paperBasisExpProduct_analytic_dot (List.finRange m) (fun i => (b i:Mat d))
    (fun i u => paperGeneratedChartCoordDot G b q i u) x
    (fun i _ => (paperGeneratedChartCoordDot G b q i).analyticAt _)

theorem paperGeneratedBasisFactor_fderiv_zero_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    HasFDerivAt (paperGeneratedBasisFactorDot G b q) (paperGeneratedChartEmbedDot G q) 0 := by
  have h := paperBasisExpProduct_linear_hasFDerivAt_zero_dot (List.finRange m)
    (fun i => (b i:Mat d)) (paperGeneratedChartCoordDot G b q)
  have he : paperBasisExpProductLinearJacDot (List.finRange m) (fun i => (b i:Mat d))
      (paperGeneratedChartCoordDot G b q) = paperGeneratedChartEmbedDot G q := by
    unfold paperBasisExpProductLinearJacDot
    rw [←Fin.sum_univ_def]
    apply ContinuousLinearMap.ext
    intro x
    change (∑ i : Fin m, (paperGeneratedChartCoordDot G b q i).smulRight (b i:Mat d)) x =
      paperGeneratedChartEmbedDot G q x
    simp only [FunLike.coe_sum,Finset.sum_apply,ContinuousLinearMap.smulRight_apply,
      paperGeneratedChartCoord_apply_dot,paperGeneratedChartEmbed_apply_dot]
    simpa only [map_sum,map_smul] using! congrArg G.toSubmodule.subtype (b.sum_repr (q x))
  rw [he] at h
  exact h

/-- Ambient local chart with the generated-group factor and a
literal linear complement factor. -/
def paperGeneratedActualChartDot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (x : Mat d) : Mat d :=
  paperGeneratedBasisFactorDot G b q x*(1+paperGeneratedChartComplementDot G q x)

theorem paperGeneratedActualChart_zero_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    paperGeneratedActualChartDot G b q 0=1 := by
  rw [paperGeneratedActualChartDot,paperGeneratedBasisFactor_zero_dot,map_zero,add_zero,Matrix.one_mul]

theorem paperGeneratedActualChart_analytic_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (x : Mat d) :
    AnalyticAt ℝ (paperGeneratedActualChartDot G b q) x :=
  (paperGeneratedBasisFactor_analytic_dot G b q x).mul
    (analyticAt_const.add ((paperGeneratedChartComplementDot G q).analyticAt _))

theorem paperGeneratedActualChart_fderiv_zero_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    HasFDerivAt (paperGeneratedActualChartDot G b q)
      (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) 0 := by
  have hU := paperGeneratedBasisFactor_fderiv_zero_dot G b q
  have hP := ((paperGeneratedChartComplementDot G q).hasFDerivAt (x:=(0:Mat d))).const_add (1:Mat d)
  have he : paperGeneratedChartComplementDot G q + paperGeneratedChartEmbedDot G q =
      (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) := by
    apply ContinuousLinearMap.ext
    intro x
    change (paperGeneratedChartComplementDot G q) x + (paperGeneratedChartEmbedDot G q) x = x
    simp only [paperGeneratedChartComplement_apply_dot,paperGeneratedChartEmbed_apply_dot,sub_add_cancel]
  have h := hU.mul' hP
  refine h.congr_fderiv ?_
  refine Eq.trans ?_ he
  apply ContinuousLinearMap.ext
  intro x
  rw [paperGeneratedBasisFactor_zero_dot,map_zero,add_zero]
  change 1 * (paperGeneratedChartComplementDot G q x) + (paperGeneratedChartEmbedDot G q x) * 1 =
    paperGeneratedChartComplementDot G q x + paperGeneratedChartEmbedDot G q x
  rw [one_mul, mul_one]

theorem paperGeneratedActualChart_strictDeriv_zero_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    HasStrictFDerivAt (paperGeneratedActualChartDot G b q)
      (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) 0 := by
  obtain ⟨p,hp⟩ := paperGeneratedActualChart_analytic_dot G b q 0
  have h := hp.hasStrictFDerivAt
  have he := h.hasFDerivAt.unique (paperGeneratedActualChart_fderiv_zero_dot G b q)
  rw [he] at h
  exact h

def paperGeneratedActualChartInverseDot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) : Mat d → Mat d :=
  (paperGeneratedActualChart_strictDeriv_zero_dot G b q).localInverse _ _ _

theorem paperGeneratedActualChartInverse_one_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    paperGeneratedActualChartInverseDot G b q 1=0 := by
  have h := (paperGeneratedActualChart_strictDeriv_zero_dot G b q).localInverse_apply_image
  rw [paperGeneratedActualChart_zero_dot] at h
  exact h

theorem paperGeneratedActualChartInverse_right_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    ∀ᶠ x : Mat d in 𝓝 1, paperGeneratedActualChartDot G b q
      (paperGeneratedActualChartInverseDot G b q x)=x := by
  have h := (paperGeneratedActualChart_strictDeriv_zero_dot G b q).eventually_right_inverse
  rw [paperGeneratedActualChart_zero_dot] at h
  exact h

theorem paperGeneratedActualChartInverse_analytic_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) :
    AnalyticAt ℝ (paperGeneratedActualChartInverseDot G b q) 1 := by
  let W := (paperGeneratedActualChart_strictDeriv_zero_dot G b q).toOpenPartialHomeomorph
    (paperGeneratedActualChartDot G b q)
  have hx : (0 : Mat d) ∈ W.source :=
    (paperGeneratedActualChart_strictDeriv_zero_dot G b q).mem_toOpenPartialHomeomorph_source
  have h : AnalyticAt ℝ (W : Mat d → Mat d) 0 := paperGeneratedActualChart_analytic_dot G b q 0
  have h' : fderiv ℝ (W : Mat d → Mat d) 0 =
      (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) :=
    (paperGeneratedActualChart_fderiv_zero_dot G b q).fderiv
  have ha := W.analyticAt_symm' (i:=ContinuousLinearEquiv.refl ℝ (Mat d)) hx h h'
  change AnalyticAt ℝ (paperGeneratedActualChartInverseDot G b q)
    (paperGeneratedActualChartDot G b q 0) at ha
  rw [paperGeneratedActualChart_zero_dot] at ha
  exact ha

/-- Genuine local second-kind analytic realization of an actual
matrix curve through identity whose ordinary left logarithmic
derivative lies in the given Lie subalgebra. Fixed basis only;
no claimed uniform radius in a varying scaled frame. -/
theorem paperMatrixCurve_secondKind_realization_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d →ₗ[ℝ] G) (hq : ∀ x : G,q (x:Mat d)=x)
    (Z : ℝ → Mat d) (hZ : AnalyticAt ℝ Z 0) (hZ₀ : Z 0=1)
    (hLeft : ∀ᶠ t : ℝ in 𝓝 0, paperMatrixLeftBodyDot Z t ∈ G) :
    ∃ a : Fin m → ℝ → ℝ,
      (∀ i, AnalyticAt ℝ (a i) 0) ∧ (∀ i,a i 0=0) ∧
      Z =ᶠ[𝓝 0] (fun t => paperBasisExpProductDot (List.finRange m) (fun i => (b i:Mat d))
        (fun i => a i t)) := by
  let c := fun t => paperGeneratedActualChartInverseDot G b q (Z t)
  let P := paperGeneratedChartComplementDot G q
  let U := fun t => paperGeneratedBasisFactorDot G b q (c t)
  let B := fun t => P (c t)
  let a := fun i t => paperGeneratedChartCoordDot G b q i (c t)
  have hc : AnalyticAt ℝ c 0 := by
    have h : AnalyticAt ℝ (paperGeneratedActualChartInverseDot G b q) (Z 0) := by
      rw [hZ₀]; exact paperGeneratedActualChartInverse_analytic_dot G b q
    exact h.comp hZ
  have hc₀ : c 0=0 := by dsimp [c]; rw [hZ₀,paperGeneratedActualChartInverse_one_dot]
  have hU : AnalyticAt ℝ U 0 :=
    (paperGeneratedBasisFactor_analytic_dot G b q (c 0)).comp hc
  have hB : AnalyticAt ℝ B 0 := (P.analyticAt _).comp hc
  have hU₀ : U 0=1 := by dsimp [U]; rw [hc₀,paperGeneratedBasisFactor_zero_dot]
  have hB₀ : B 0=0 := by dsimp [B]; rw [hc₀,map_zero]
  have ht : Tendsto Z (𝓝 0) (𝓝 (1:Mat d)) := by
    simpa only [hZ₀] using! hZ.continuousAt.tendsto
  have hFac : Z =ᶠ[𝓝 0] (fun t => U t*(1+B t)) := by
    filter_upwards [ht.eventually (paperGeneratedActualChartInverse_right_dot G b q)] with t ht'
    exact ht'.symm
  have hBfix : (fun t => P (B t)) =ᶠ[𝓝 0] B :=
    Eventually.of_forall fun t => paperGeneratedChartComplement_idempotent_dot G q hq (c t)
  have hZleft : ∀ᶠ t in 𝓝 0, P (paperMatrixLeftBodyDot Z t)=0 :=
    hLeft.mono fun t ht' => paperGeneratedChartComplement_kills_dot G q hq _ ht'
  have hUleft : ∀ᶠ t in 𝓝 0, P (paperMatrixLeftBodyDot U t)=0 := by
    filter_upwards [hc.eventually_analyticAt] with t hct
    apply paperGeneratedChartComplement_kills_dot G q hq
    exact paperBasisExpProduct_leftBody_mem_dot G (List.finRange m)
      (fun i => (b i:Mat d)) a t (fun i _ => (b i).property)
      (fun i _ => ((paperGeneratedChartCoordDot G b q i).analyticAt _).comp hct)
  have hzero := paperMatrixComplementFactor_zero_dot Z U B P hZ hU hB hZ₀ hU₀ hB₀ hFac hBfix hZleft hUleft
  refine ⟨a,fun i => ((paperGeneratedChartCoordDot G b q i).analyticAt _).comp hc,
    fun i => by simp only [a,hc₀,map_zero],?_⟩
  filter_upwards [hFac,hzero] with t hF hB'
  simpa only [hB',add_zero,Matrix.mul_one,U,a,paperGeneratedBasisFactorDot] using hF

#print axioms paperBasisExpProduct_linear_hasFDerivAt_zero_dot
#print axioms paperGeneratedChartComplement_kills_dot
#print axioms paperGeneratedChartComplement_idempotent_dot
#print axioms paperGeneratedBasisFactor_fderiv_zero_dot
#print axioms paperGeneratedActualChart_fderiv_zero_dot
#print axioms paperGeneratedActualChart_strictDeriv_zero_dot
#print axioms paperGeneratedActualChartInverse_one_dot
#print axioms paperGeneratedActualChartInverse_right_dot
#print axioms paperGeneratedActualChartInverse_analytic_dot
#print axioms paperMatrixCurve_secondKind_realization_dot
end Flandrin.Graph
