module
public import CarrierVerticalRate
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Convexity from vertical domination

Paper I, Theorem 3.2. The directional second derivatives of the real
part of a holomorphic function in orthogonal directions have opposite
signs. The vertical restriction has a maximum at the real point.
-/

noncomputable section
open scoped Topology
open Filter
namespace Wigner.NegativeCorrection

private theorem second_deriv_nonpos {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (h : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hf
  have hm := isLocalMin_of_deriv_deriv_pos hf h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [h, hm] with t ht ht' using le_antisymm ht ht'
  have hh : deriv (deriv f) 0 = 0 := by
    rw [he.deriv.deriv_eq]
    simp
  exact hf.ne' hh

theorem convexOn_of_verticalProfile_nonpos {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hv : ∀ x t, verticalProfile F x t ≤ 0) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (F x).re) := by
  let f (x : ℝ) := (F x).re
  have hf (x : ℝ) : HasDerivAt f (deriv F x).re x :=
    (hF x).hasDerivAt.real_of_complex
  have hf' (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv F) x).re x := by
    rw [show deriv f = fun y : ℝ => (deriv F y).re from funext fun y => (hf y).deriv]
    exact (hF.analyticAt _).deriv.differentiableAt.hasDerivAt.real_of_complex
  refine convexOn_univ_of_deriv2_nonneg (f := f) (fun t => (hf t).differentiableAt)
    (fun t => (hf' t).differentiableAt) ?_
  intro x
  change 0 ≤ deriv (deriv f) x
  rw [(hf' x).deriv]
  let Z (z : ℂ) := (x : ℂ) + z * Complex.I
  let g (t : ℝ) := (F (Z t)).re
  have hz (z : ℂ) : HasDerivAt Z Complex.I z := by
    simpa only [one_mul] using (((hasDerivAt_id' z).mul_const Complex.I).const_add (x : ℂ))
  have hg (t : ℝ) : HasDerivAt g (deriv F (Z t) * Complex.I).re t :=
    ((hF (Z t)).hasDerivAt.comp (t : ℂ) (hz t)).real_of_complex
  have hg' : HasDerivAt (deriv g) (-(deriv (deriv F) x).re) 0 := by
    rw [show deriv g = fun t : ℝ => (deriv F (Z t) * Complex.I).re from
      funext fun t => (hg t).deriv]
    have h2 := (((hF.analyticAt (Z (0 : ℝ))).deriv.differentiableAt.hasDerivAt.comp
      (↑(0 : ℝ) : ℂ) (hz _)).mul_const Complex.I).real_of_complex
    simpa only [Z, Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero, mul_assoc,
      Complex.I_mul_I, mul_neg, mul_one, Complex.neg_re] using h2
  have hm : IsLocalMax g 0 := by
    refine Eventually.of_forall fun t => ?_
    simpa [g, Z] using sub_nonpos.mp (hv x t)
  have hq := second_deriv_nonpos (hg 0).continuousAt hm
  rw [hg'.deriv] at hq
  exact neg_nonpos.mp hq

#print axioms convexOn_of_verticalProfile_nonpos
end Wigner.NegativeCorrection
