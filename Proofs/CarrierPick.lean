module
public import CarrierVerticalRate
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# A slit-plane proof of the positive pair in Paper I, Theorem 3.2

For the normalized limit, nonnegativity on the whole real line is
available. If the upper half-plane maps into its closure, the strong
maximum principle and reflection imply that g+1 misses the closed
negative axis unless g is constant. The bounded entire function
exp(i log(g+1)) then gives the contradiction by Liouville.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex
open scoped Topology ComplexConjugate

theorem entire_slit_constant {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hs : ∀ z, g z + 1 ∈ slitPlane) (u v : ℂ) : g u = g v := by
  let f := fun z => exp (I * log (g z + 1))
  have hd (z : ℂ) : HasDerivAt f (f z * (I * (deriv g z / (g z+1)))) z :=
    ((((hg z).hasDerivAt.add_const (1 : ℂ)).clog (hs z)).const_mul I).cexp
  have hf : Differentiable ℂ f := fun z => (hd z).differentiableAt
  have hb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp Real.pi, ?_⟩
    rintro _ ⟨z,rfl⟩
    simp only [f, Complex.norm_exp, Complex.mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub, log_im, Real.exp_le_exp]
    linarith [neg_pi_lt_arg (g z+1)]
  have he : f = fun _ => f 0 := funext fun z => hf.apply_eq_apply_of_bounded hb z 0
  apply is_const_of_deriv_eq_zero hg _ u v
  intro z
  have he' := (hd z).deriv
  rw [he, deriv_const] at he'
  have hn : f 0 ≠ 0 := exp_ne_zero _
  have h := (mul_eq_zero.mp he'.symm).resolve_left hn
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)).resolve_right
    (slitPlane_ne_zero (hs z))

theorem pick_strict {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hdist : g 0 ≠ g 1) (hp : ∀ z : ℂ, 0 < z.im → 0 ≤ (g z).im)
    {z : ℂ} (hz : 0 < z.im) : 0 < (g z).im := by
  by_contra! hh
  let f := fun w => exp (I * g w)
  have hd (w : ℂ) : HasDerivAt f (f w * (I * deriv g w)) w :=
    ((hg w).hasDerivAt.const_mul I).cexp
  have hf : Differentiable ℂ f := fun w => (hd w).differentiableAt
  have hm : IsLocalMax (norm ∘ f) z := by
    filter_upwards [continuous_im.continuousAt.tendsto.eventually_const_lt hz] with w hw
    change ‖f w‖ ≤ ‖f z‖
    simp only [f, Complex.norm_exp, Complex.mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub, Real.exp_le_exp]
    exact neg_le_neg (hh.trans (hp w hw))
  have he : f = fun _ => f z :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun w _ => hf.analyticAt w)
      (fun _ _ => analyticAt_const)
      (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hf) hm)
  apply hdist
  apply is_const_of_deriv_eq_zero hg _ 0 1
  intro w
  have he' := (hd w).deriv
  rw [he, deriv_const] at he'
  have hn : f z ≠ 0 := exp_ne_zero _
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he'.symm).resolve_left hn)).resolve_left I_ne_zero


theorem exists_lower_image_of_nonneg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hr : ∀ t : ℝ, (g t).im = 0) (hn : ∀ t : ℝ, 0 ≤ (g t).re)
    (hdist : g 0 ≠ g 1) : ∃ z : ℂ, 0 < z.im ∧ (g z).im < 0 := by
  by_contra! hp
  apply hdist
  apply entire_slit_constant hg
  intro z
  rw [Complex.mem_slitPlane_iff, add_re, one_re, add_im, one_im, add_zero]
  rcases lt_trichotomy 0 z.im with hz | hz | hz
  · exact Or.inr (pick_strict hg hdist hp hz).ne'
  · have h : (↑z.re : ℂ) = z := Complex.ext rfl hz
    exact Or.inl (add_pos_of_nonneg_of_pos (by simpa only [h] using hn z.re) one_pos)
  · have h := pick_strict hg hdist hp (z := conj z) (by simpa using hz)
    rw [entire_real_conj hg hr, conj_im] at h
    exact Or.inr (neg_pos.mp h).ne

#print axioms exists_lower_image_of_nonneg
end Wigner.NegativeCorrection
