module
public import CarrierVerticalRate
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Positive points with nonzero curvature

Paper I, Theorem 3.2, vertical-line argument. If the second derivative
vanishes wherever an analytic function is positive, a single positive
point forces the function to be affine. Evenness and the value at zero
exclude that possibility for the vertical profile.
-/

noncomputable section
open scoped ComplexConjugate Topology
open Filter
namespace Wigner.NegativeCorrection

variable {F : ℂ → ℂ}

theorem verticalProfile_analytic (hF : Differentiable ℂ F) (x t : ℝ) :
    AnalyticAt ℝ (verticalProfile F x) t := by
  let z (t : ℝ) := (x : ℂ) + (t : ℂ) * Complex.I
  have hz : AnalyticAt ℝ z t :=
    analyticAt_const.fun_add ((Complex.ofRealCLM.analyticAt t).fun_mul analyticAt_const)
  have hf : AnalyticAt ℝ (fun t => F (z t)) t :=
    ((hF.analyticAt _).restrictScalars (𝕜 := ℝ)).fun_comp hz
  exact ((Complex.reCLM.analyticAt _).fun_comp hf).fun_sub analyticAt_const

theorem verticalProfile_even (hF : Differentiable ℂ F) (hr : ∀ t : ℝ, (F t).im = 0)
    (x : ℝ) : Function.Even (verticalProfile F x) := by
  intro t
  have h : (x : ℂ) + ↑(-t) * Complex.I = conj ((x : ℂ) + (t : ℂ) * Complex.I) := by
    simp
  rw [verticalProfile, verticalProfile, h, entire_real_conj hF hr, Complex.conj_re]

theorem verticalProfile_zero (F : ℂ → ℂ) (x : ℝ) : verticalProfile F x 0 = 0 := by
  simp [verticalProfile]

theorem exists_pos_deriv2_ne_zero {g : ℝ → ℝ}
    (ha : ∀ t, AnalyticAt ℝ g t) (he : Function.Even g) (h0 : g 0 = 0)
    {y : ℝ} (hy : 0 < g y) :
    ∃ t, 0 < g t ∧ deriv (deriv g) t ≠ 0 := by
  by_contra! hneg
  have hl : deriv (deriv g) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(ha y).continuousAt.tendsto.eventually_const_lt hy] with t ht
    exact hneg t ht
  have hz : deriv (deriv g) = (fun _ => 0) :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (fun t _ => (ha t).deriv.deriv)
      (fun _ _ => analyticAt_const) hl
  have h1 : deriv g 0 = 0 := by
    have hd := deriv_comp_neg g 0
    rw [show (fun t => g (-t)) = g from funext he, neg_zero] at hd
    linarith
  have h2 (t : ℝ) : deriv g t = 0 :=
    (is_const_of_deriv_eq_zero (fun s => (ha s).deriv.differentiableAt)
      (fun s => congrFun hz s) t 0).trans h1
  exact hy.ne ((is_const_of_deriv_eq_zero (fun t => (ha t).differentiableAt) h2 y 0).trans h0).symm

theorem exists_verticalProfile_pos_deriv2_ne_zero (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) {x y : ℝ} (hy : 0 < verticalProfile F x y) :
    ∃ t, 0 < verticalProfile F x t ∧ deriv (deriv (verticalProfile F x)) t ≠ 0 :=
  exists_pos_deriv2_ne_zero (verticalProfile_analytic hF x) (verticalProfile_even hF hr x)
    (verticalProfile_zero F x) hy

#print axioms verticalProfile_analytic
#print axioms verticalProfile_even
#print axioms exists_verticalProfile_pos_deriv2_ne_zero
end Wigner.NegativeCorrection
