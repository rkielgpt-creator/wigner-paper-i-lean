module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A weighted coefficient estimate on the complex plane

Cauchy's formula on circles and polar integration give the sharp norm of
the Taylor coefficient functional.  We retain a Gaussian majorant directly,
so no completeness or basis theorem for a Fock space is needed.
-/

noncomputable section

namespace Wigner.Fock

open Complex MeasureTheory Set Metric Real

/-- Taylor coefficient with the factorial divided out. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

theorem coeff_circle {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    circleAverage (fun z : ℂ => (z ^ n)⁻¹ • f z) 0 r = coeff f n := by
  rw [circleAverage_eq_circleIntegral hr.ne']
  have e (z : ℂ) :
      (z - 0)⁻¹ • ((z ^ n)⁻¹ • f z) = (1 / (z - 0) ^ (n + 1)) • f z := by
    rw [smul_smul, sub_zero, pow_succ, one_div, mul_inv_rev]
  simp_rw [e]
  rw [hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n]
  simp only [smul_eq_mul, coeff]
  field_simp

theorem coeff_circle_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {r : ℝ}
    (hr : 0 < r) : ‖coeff f n‖ * r ^ n ≤ circleAverage (fun z => ‖f z‖) 0 r := by
  have h := norm_circleAverage_le_circleAverage_norm
    (f := fun z : ℂ => (z ^ n)⁻¹ • f z) (c := 0) (R := r)
  rw [coeff_circle hf n hr] at h
  have h' : circleAverage (fun z : ℂ => ‖(z ^ n)⁻¹ • f z‖) 0 r =
      (r ^ n)⁻¹ * circleAverage (fun z => ‖f z‖) 0 r := by
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    exact circleAverage_congr_sphere fun z hz => by
      rw [norm_smul, norm_inv, norm_pow, mem_sphere_zero_iff_norm.mp hz,
        abs_of_pos hr, smul_eq_mul]
  rw [h'] at h
  rwa [mul_comm, ← le_inv_mul_iff₀ (pow_pos hr n)]

theorem coeff_circle_sq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ‖coeff f n‖ ^ 2 * r ^ (2 * n) ≤ circleAverage (fun z => ‖f z‖ ^ 2) 0 r := by
  let a := ‖coeff f n‖ * r ^ n
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ : CircleIntegrable (fun z => (2*a) • ‖f z‖) 0 r :=
    ((continuous_const (y := 2*a)).smul hf.continuous.norm).continuousOn.circleIntegrable hr.le
  have h₂ : CircleIntegrable (fun z => ‖f z‖ ^ 2) 0 r :=
    (hf.continuous.norm.pow 2).continuousOn.circleIntegrable hr.le
  have h₃ : CircleIntegrable (fun _ => a ^ 2) 0 r :=
    continuous_const.continuousOn.circleIntegrable hr.le
  have h₄ : CircleIntegrable (fun z => ‖f z‖ ^ 2 + a ^ 2) 0 r :=
    ((hf.continuous.norm.pow 2).add continuous_const).continuousOn.circleIntegrable hr.le
  have h := circleAverage_mono h₁ h₄ (by
    intro z _
    rw [smul_eq_mul]
    linarith only [sq_nonneg (‖f z‖ - a)])
  rw [circleAverage_fun_smul, smul_eq_mul, circleAverage_fun_add h₂ h₃, circleAverage_const] at h
  have ha' : a ≤ circleAverage (fun z => ‖f z‖) 0 r := coeff_circle_bound hf n hr
  have hs : a ^ 2 ≤ circleAverage (fun z => ‖f z‖ ^ 2) 0 r := by
    linarith only [h, mul_le_mul_of_nonneg_left ha' ha]
  simpa [a, mul_pow, ← pow_mul, Nat.mul_comm n 2] using hs

theorem circle_polar {f : ℂ → ℝ} (h : (∫ z, f z) ≠ 0) :
    (∫ z, f z) = ∫ r in Ioi (0 : ℝ), 2 * π * r * circleAverage f 0 r := by
  let F := fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)
  have h' := Complex.integral_comp_polarCoord_symm f
  rw [_root_.polarCoord_target, Measure.volume_eq_prod] at h'
  have hi : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    by_contra hn
    exact h (h'.symm.trans (integral_undef hn))
  rw [← h', setIntegral_prod F hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  have He (t : ℝ) : Complex.polarCoord.symm (r,t) = circleMap 0 r t := by
    simp [circleMap, Complex.exp_mul_I]
  simp only [F, He, smul_eq_mul]
  rw [integral_const_mul, circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t => f (circleMap 0 r t)) (-π), zero_add,
    show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo, smul_eq_mul]
  field_simp

theorem circle_comparison {f g : ℂ → ℝ} (hg : 0 < ∫ z, g z)
    (hb : ∀ r : ℝ, 0 < r → circleAverage f 0 r ≤ circleAverage g 0 r) :
    (∫ z, f z) ≤ ∫ z, g z := by
  by_cases hf : (∫ z, f z) = 0
  · exact hf.le.trans hg.le
  have h₁ := circle_polar hf
  have h₂ := circle_polar hg.ne'
  rw [h₁, h₂]
  apply setIntegral_mono_on _ _ measurableSet_Ioi
  · intro r hr
    exact mul_le_mul_of_nonneg_left (hb r hr) (by have : 0 < r := hr; positivity)
  · exact Classical.byContradiction fun hn => hf (h₁.trans (integral_undef hn))
  · exact Classical.byContradiction fun hn => hg.ne' (h₂.trans (integral_undef hn))

theorem mono_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2*n) * Real.exp (-a * ‖z‖ ^ 2)) =
      π * (a ^ (n+1))⁻¹ * n.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ↑(2*n)) (by norm_num)
    (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]) ha
  rw [show (↑(2*n) + 2)/2 = (n : ℝ)+1 by push_cast; ring,
    show -(↑(2*n) + 2)/2 = -((n : ℝ)+1) by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg ha.le, ← Nat.cast_add_one, Real.rpow_natCast,
    show 2*π/2 = π by ring] at h
  simpa only [Real.rpow_natCast, Real.rpow_two] using h

theorem translated_gaussian {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (∫ z : ℂ, Real.exp (-a * ‖z-w‖ ^ 2)) = π / a := by
  rw [integral_sub_right_eq_self (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) w]
  simpa [div_eq_mul_inv] using mono_moment ha 0

/-- One coefficient of an entire function subject to a shifted Gaussian bound. -/
theorem weighted_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (w : ℂ)
    (h : ∀ z : ℂ, A * ‖f z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2) ≤ B * Real.exp (-b * ‖z-w‖ ^ 2)) :
    A * ‖coeff f n‖ ^ 2 * n.factorial * b ≤ B * a ^ (n + 1) := by
  let F := fun z : ℂ =>
    (A * ‖coeff f n‖ ^ 2) * (‖z‖ ^ (2*n) * Real.exp (-a * ‖z‖ ^ 2))
  let G := fun z : ℂ => B * Real.exp (-b * ‖z-w‖ ^ 2)
  have IF : (∫ z, F z) =
      (A * ‖coeff f n‖ ^ 2) * (π * (a ^ (n+1))⁻¹ * n.factorial) := by
    unfold F
    rw [integral_const_mul, mono_moment ha]
  have IG : (∫ z, G z) = B * (π / b) := by
    unfold G
    rw [integral_const_mul, translated_gaussian hb]
  have hi : (∫ z, F z) ≤ ∫ z, G z := by
    apply circle_comparison (by rw [IG]; positivity)
    intro r hr
    have hF : circleAverage F 0 r =
        (A * Real.exp (-a * r ^ 2)) * (‖coeff f n‖ ^ 2 * r ^ (2*n)) := by
      apply circleAverage_const_on_circle
      intro z hz
      unfold F
      rw [mem_sphere_zero_iff_norm.mp hz, abs_of_pos hr]
      ring
    rw [hF]
    have hs := mul_le_mul_of_nonneg_left (coeff_circle_sq hf n hr)
      (show 0 ≤ A * Real.exp (-a * r ^ 2) by positivity)
    apply hs.trans
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    apply circleAverage_mono _ _ (by
      intro z hz
      have hn : ‖z‖ = r := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hr)
      rw [smul_eq_mul, ← hn, mul_right_comm]
      exact h z)
    · exact ((continuous_const (y := A * Real.exp (-a * r ^ 2))).smul (hf.continuous.norm.pow 2)).continuousOn.circleIntegrable hr.le
    · exact (show Continuous G by unfold G; fun_prop).continuousOn.circleIntegrable hr.le
  rw [IF, IG] at hi
  field_simp at hi
  linarith only [hi]

#print axioms weighted_coeff

end Wigner.Fock
