module
public import WignerSupplementGeneralDyadicScalarInputDot
public import CompareFlow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-! The actual symplectic comparison is a symmetric product of
two analytic curves through the identity, using the very same
local matrix logarithm already used in the verified comparison
and its literal analytic square root. The remaining theorem is
a general scalar singular-Radon bound for such curves, not a
replacement by a particular shear or by smoothness of the curve. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Filter NormedSpace Matrix MeasureTheory
open scoped Matrix.Norms.Operator Topology ENNReal
variable {d : ℕ}

theorem paperLocalLog_analytic_dot (d : ℕ) :
    AnalyticAt ℝ (@localLog d) 1 := by
  let W := (matrix_exp_deriv d).toOpenPartialHomeomorph exp
  have hx : (0 : Mat d) ∈ W.source := (matrix_exp_deriv d).mem_toOpenPartialHomeomorph_source
  have h : AnalyticAt ℝ (W : Mat d → Mat d) 0 :=
    NormedSpace.exp_analytic (𝕂 := ℝ) _
  have h' : fderiv ℝ (W : Mat d → Mat d) 0 = (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) :=
    (matrix_exp_deriv d).hasFDerivAt.fderiv
  have ha := W.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ (Mat d)) hx h h'
  change AnalyticAt ℝ (@localLog d) (exp (0:Mat d)) at ha
  rw [exp_zero] at ha
  exact ha

theorem paperCoeffC_axis_analytic_dot (P Q : Mat d) :
    AnalyticAt ℝ (fun x : ℝ => coeffC P Q x 0) 0 := by
  have hj : AnalyticAt ℝ (fun x : ℝ => paperJ d * mix P Q x 0) 0 :=
    analyticAt_const.mul ((analyticAt_id.smul analyticAt_const).add
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℝ) • Q) 0))
  have hi : AnalyticAt ℝ (fun x : ℝ => 1 - paperJ d * mix P Q x 0) 0 :=
    analyticAt_const.sub hj
  have hunit : IsUnit (1-paperJ d*mix P Q 0 0) := by simp [mix]
  have hInv0 : AnalyticAt ℝ Ring.inverse (1-paperJ d*mix P Q 0 0) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) hunit.unit)
  have hInv := hInv0.comp (f:=fun x : ℝ => 1-paperJ d*mix P Q x 0) (x:=0) hi
  have hEq : AnalyticAt ℝ (fun x : ℝ => (1-paperJ d*mix P Q x 0)⁻¹) 0 := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse,Function.comp_def] using hInv
  exact hEq.mul (analyticAt_const.add hj)

theorem paperHalfCayley_analytic_dot (Q : Mat d) :
    AnalyticAt ℝ (halfCayley Q) 0 := by
  have hC := paperCoeffC_axis_analytic_dot Q Q
  have hlog : AnalyticAt ℝ (@localLog d) (coeffC Q Q 0 0) := by
    rw [coeffC_zero]
    exact paperLocalLog_analytic_dot d
  have hs : AnalyticAt ℝ (fun x : ℝ => (1/2:ℝ) • localLog (coeffC Q Q x 0)) 0 :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1/2:ℝ)) 0).smul (hlog.comp (f:=fun x : ℝ => coeffC Q Q x 0) (x:=0) hC)
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp hs

theorem paperComparisonC_analytic_dot (P Q : Mat d) :
    AnalyticAt ℝ (Function.uncurry (comparisonC P Q)) (0 : ℝ × ℝ) := by
  have hx : AnalyticAt ℝ (fun p : ℝ × ℝ => coeffC P Q p.1 0) 0 :=
    (paperCoeffC_axis_analytic_dot P Q).comp (f:=fun p : ℝ × ℝ => p.1) (x:=0) analyticAt_fst
  have hy : AnalyticAt ℝ (fun p : ℝ × ℝ => halfCayley Q p.2) 0 :=
    (paperHalfCayley_analytic_dot Q).comp (f:=fun p : ℝ × ℝ => p.2) (x:=0) analyticAt_snd
  exact (hy.mul hx).mul hy

/-- Raw scalar estimate with the same testing and output window.
There is deliberately no assumption that every translate of the
window lies in itself; the scalar test vanishes outside its
support. The smaller-window representation transfer is separate. -/
def GeneralOrderedScalarEstimateDot {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
    (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
    (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
    ∀ a b : ℝ, ScalarMaskEstimate μ S T g s ψ χ a b r C

/-- The exact scalar analytic theorem needed to discharge the
general quadratic Lemma 5.2. It is a PROPOSITION, not an axiom or
a proved declaration. X and Y are arbitrary analytic local curves
through identity in the actual real symplectic matrix group,
where Y is the half-curve of the symmetric product. This is a
consequence of the full, still-unformalized analytic Lie-group
Stein–Street theorem; it does not assert that theorem for every
finite-dimensional analytic Lie group. -/
def GeneralSymplecticProductScalarPrincipleDot (d : ℕ) : Prop :=
  ∀ X Y : ℝ → Mat d,
    AnalyticAt ℝ X 0 → AnalyticAt ℝ Y 0 → X 0 = 1 → Y 0 = 1 →
    (∀ᶠ x in 𝓝 (0:ℝ), X x ∈ Matrix.symplecticGroup (Fin d) ℝ) →
    (∀ᶠ y in 𝓝 (0:ℝ), Y y ∈ Matrix.symplecticGroup (Fin d) ℝ) →
    ∃ ρ : ℝ, 0 < ρ ∧
      GeneralOrderedScalarEstimateDot Measure.haar (spWindow d ρ) (spWindow d ρ)
        (fun p : ℝ × ℝ => spImage (Y p.2 * X p.1 * Y p.2))

theorem general_sp_scalar_of_analytic_product_dot (P Q : Mat d)
    (hp : P.IsSymm) (hq : Q.IsSymm)
    (h : GeneralSymplecticProductScalarPrincipleDot d) : GeneralSpScalarInputDot P Q := by
  have hx : ∀ᶠ x in 𝓝 (0:ℝ), coeffC P Q x 0 ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    exact ht.eventually (coeffC_symplectic hp hq)
  obtain ⟨ρ,hρ,r₀,hr₀,hb⟩ := h (fun x => coeffC P Q x 0) (halfCayley Q)
    (paperCoeffC_axis_analytic_dot P Q) (paperHalfCayley_analytic_dot Q)
    (coeffC_zero P Q) (halfCayley_zero Q) hx (halfCayley_symplectic hq)
  exact ⟨ρ,r₀,hρ,hr₀,hb⟩

#print axioms paperLocalLog_analytic_dot
#print axioms paperCoeffC_axis_analytic_dot
#print axioms paperHalfCayley_analytic_dot
#print axioms paperComparisonC_analytic_dot
#print axioms general_sp_scalar_of_analytic_product_dot
end Flandrin.Graph
