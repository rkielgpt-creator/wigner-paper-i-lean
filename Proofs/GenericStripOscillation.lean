module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Angular estimates for the subcritical and critical strip perturbations

Account 5. The two estimates before and at bp:oscillatory of generic.tex,
PR #1 revision 8d1033aa. A full turn contains 2k periods of cos²(kθ).
The constants below are chosen before the frequency.
-/

noncomputable section
namespace Wigner.Strip.Generic
open Real Set MeasureTheory

/-- Angular mean over a full turn. -/
def angularMean (f : ℝ → ℝ) : ℝ := (∫ t in 0..2*π, f t) / (2*π)

/-- One period of the squared cosine, with arbitrary starting point. -/
theorem cos_sq_cell {k a b : ℝ} (hk : 0 < k) (h : b - a = π / k) :
    (∫ t in a..b, cos (k * t) ^ 2) = (b - a) / 2 := by
  have hphase : k * b = k * a + π := by
    have he : k * (b - a) = π := by rw [h, mul_div_cancel₀ _ hk.ne']
    linarith
  apply mul_left_cancel₀ hk.ne'
  rw [intervalIntegral.mul_integral_comp_mul_left (f := fun t => cos t ^ 2),
    integral_cos_sq, hphase, cos_add_pi, sin_add_pi, h, ← mul_div_assoc, mul_div_cancel₀ _ hk.ne']
  ring

/-- A log-Lipschitz weight cannot concentrate entirely at the zeros on
any single cell. The factor is uniform over the cell and the frequency. -/
theorem weighted_cos_sq_cell {k L a b : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hL : 0 ≤ L) (h : b - a = π / k)
    (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hl : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |log (f t) - log (f u)| ≤ L * k * |t - u|) :
    exp (-(L * π)) / 2 * (∫ t in a..b, f t) ≤ ∫ t in a..b, f t * cos (k*t) ^ 2 := by
  have hab : a ≤ b := sub_nonneg.mp (by rw [h]; positivity)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  have hratio (t : ℝ) (ht : t ∈ Icc a b) : exp (-(L * π)) * f t ≤ f u := by
    have hdist := abs_sub_le_of_le_of_le ht.1 ht.2 hu.1 hu.2
    have hdiff := (abs_sub_le_iff.mp (hl t ht u hu)).1.trans
      (mul_le_mul_of_nonneg_left hdist (show 0 ≤ L * k by positivity))
    rw [h, mul_assoc, mul_div_cancel₀ _ hk.ne'] at hdiff
    calc
      _ = exp (-(L * π) + log (f t)) := by rw [exp_add, exp_log (hp t)]
      _ ≤ exp (log (f u)) := exp_le_exp.mpr (by linarith)
      _ = _ := exp_log (hp u)
  have hc : Continuous (fun t : ℝ => cos (k * t) ^ 2) := by fun_prop
  have hupper : (∫ t in a..b, exp (-(L * π)) * f t) ≤ ∫ _t in a..b, f u :=
    intervalIntegral.integral_mono_on hab ((continuous_const.mul hf).intervalIntegrable _ _)
      intervalIntegrable_const hratio
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hupper
  calc
    _ ≤ (b - a) * f u / 2 := by linarith only [hupper]
    _ = ∫ t in a..b, f u * cos (k*t) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, cos_sq_cell hk h]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab
      ((continuous_const.mul hc).intervalIntegrable _ _) ((hf.mul hc).intervalIntegrable _ _)
      (fun t ht => mul_le_mul_of_nonneg_right (hmin ht) (sq_nonneg _))

/-- The normalized estimate bp:oscillatory for arbitrary continuous positive
weights whose log-Lipschitz constant on [0, 2π] is at most L times k. -/
theorem weighted_cos_sq_mean {k : ℕ} {L : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hL : 0 ≤ L) (hf : Continuous f) (hp : ∀ t, 0 < f t)
    (hl : ∀ t ∈ Icc 0 (2*π), ∀ u ∈ Icc 0 (2*π),
      |log (f t) - log (f u)| ≤ L * k * |t - u|) :
    exp (-(L * π)) / 2 * angularMean f ≤ angularMean (fun t => f t * cos (k*t) ^ 2) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let a (i : ℕ) := (i : ℝ) * (π / k)
  have h0 : a 0 = 0 := by simp [a]
  have hend : a (2*k) = 2 * π := by
    unfold a
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ hk'.ne']
  have hstep (i : ℕ) : a (i+1) - a i = π / k := by
    unfold a
    push_cast
    ring
  have hsub (i : ℕ) (hi : i < 2*k) : Icc (a i) (a (i+1)) ⊆ Icc 0 (2*π) := by
    apply Icc_subset_Icc (by unfold a; positivity)
    rw [← hend]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)
  have hsum (g : ℝ → ℝ) (hg : Continuous g) :
      (∑ i ∈ Finset.range (2*k), ∫ t in a i..a (i+1), g t) = ∫ t in 0..2*π, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg.intervalIntegrable _ _),
      h0, hend]
  unfold angularMean
  rw [← mul_div_assoc, ← hsum f hf, ← hsum (fun t => f t * cos (k*t) ^ 2) (by fun_prop),
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  have hs := hsub i (Finset.mem_range.mp hi)
  exact weighted_cos_sq_cell hk' hL (hstep i) hf hp (fun t ht u hu => hl t (hs ht) u (hs hu))

/-- Two applications of the mean value theorem at a global minimum. -/
theorem quadratic_at_minimum {g : ℝ → ℝ} {u C : ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hmin : ∀ t, g u ≤ g t) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc u (u + 2*π), ‖deriv (deriv g) t‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc u (u + 2*π)) :
    g x - g u ≤ C * (x - u) ^ 2 := by
  have hz : deriv g u = 0 := (show IsLocalMin g u from Filter.Eventually.of_forall hmin).deriv_eq_zero
  have hu := left_mem_Icc.mpr hx.1
  have ht : ∀ t ∈ Icc u x, ‖deriv g t‖ ≤ C * (x-u) := by
    intro t h
    have hd := (convex_Icc u (u + 2*π)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hg' t) hbound (left_mem_Icc.mpr (hx.1.trans hx.2)) (Icc_subset_Icc_right hx.2 h)
    rw [hz, sub_zero, Real.norm_eq_abs (t-u), abs_of_nonneg (sub_nonneg.mpr h.1)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 u) hC)
  have hd := (convex_Icc u x).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) ht hu (right_mem_Icc.mpr hx.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1),
    mul_assoc, ← sq] at hd
  exact (le_abs_self _).trans hd

/-- The normalized exponential weight for the potential g. -/
def weight (g : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := exp (-(k : ℝ) * g t)

/-- A one-sided interval of length 2π/√k suffices, even if the minimum
falls at a seam of the usual angular coordinate. -/
theorem weight_mass {g : ℝ → ℝ} {u C : ℝ} {k : ℕ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hper : Function.Periodic g (2*π)) (hn : ∀ t, 0 ≤ g t) (hu : g u = 0)
    (hC : 0 ≤ C) (hbound : ∀ t ∈ Icc u (u + 2*π), ‖deriv (deriv g) t‖ ≤ C)
    (hk : 0 < k) :
    exp (-(C * (2*π)^2)) / √(k : ℝ) ≤ angularMean (weight g k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr : 1 ≤ √(k : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hk)
  let d := 2 * π / √(k : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hlen : d ≤ 2*π := div_le_self (by positivity) hr
  have hquad : (k : ℝ) * d^2 = (2*π)^2 := by
    rw [show d = 2*π / √(k : ℝ) from rfl, div_pow, sq_sqrt hk'.le, mul_div_cancel₀ _ hk'.ne']
  have hlow (t : ℝ) (ht : t ∈ Icc u (u+d)) : exp (-(C * (2*π)^2)) ≤ weight g k t := by
    have he := quadratic_at_minimum hg hg' (fun t => by rw [hu]; exact hn t)
      hC hbound (show t ∈ Icc u (u+2*π) from ⟨ht.1, ht.2.trans (by linarith)⟩)
    rw [hu, sub_zero] at he
    have hp : (k : ℝ) * g t ≤ C * (2*π)^2 := calc
      _ ≤ (k : ℝ) * (C * d^2) := mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (by linarith [ht.2] : t-u ≤ d) 2) hC)) hk'.le
      _ = _ := by rw [mul_left_comm, hquad]
    exact exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg hp)
  have hf : Continuous (weight g k) := (continuous_const.mul hg.continuous).rexp
  have hfp : Function.Periodic (weight g k) (2*π) := by
    intro x
    rw [weight, weight, hper x]
  have heq := hfp.intervalIntegral_add_eq u 0
  rw [zero_add] at heq
  unfold angularMean
  rw [← heq, le_div_iff₀ two_pi_pos]
  calc
    _ = ∫ _t in u..u+d, exp (-(C * (2*π)^2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold d
      ring
    _ ≤ ∫ t in u..u+d, weight g k t := intervalIntegral.integral_mono_on
      (le_add_of_nonneg_right hd.le) intervalIntegrable_const (hf.intervalIntegrable _ _) hlow
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hd.le)
      (by linarith) (Filter.Eventually.of_forall (fun t => (exp_pos _).le))
      (hf.intervalIntegrable _ _)

/-- Derive the log-Lipschitz hypothesis for the actual exponential weight. -/
theorem weight_oscillation {g : ℝ → ℝ} {L : ℝ} {k : ℕ}
    (hg : Differentiable ℝ g) (hL : 0 ≤ L)
    (hb : ∀ t ∈ Icc 0 (2*π), ‖deriv g t‖ ≤ L) (hk : 0 < k) :
    exp (-(L * π)) / 2 * angularMean (weight g k) ≤
      angularMean (fun t => weight g k t * cos (k*t) ^ 2) := by
  have hf : Continuous (weight g k) := (continuous_const.mul hg.continuous).rexp
  refine weighted_cos_sq_mean hk hL hf (fun _ => exp_pos _) ?_
  intro t ht u hu
  have h := (convex_Icc (0 : ℝ) (2*π)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hg t) hb hu ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [weight, weight, log_exp, log_exp, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg k)]
  calc
    _ ≤ (k : ℝ) * (L * |t-u|) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The normalized radial potential S/k − 1 for the angular perturbation. -/
def radialPotential (r : ℝ → ℝ) (m t : ℝ) : ℝ := r t ^ 2 / m ^ 2 - 1

private theorem trace_smooth {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}) :
    let g := fun t : ℝ => (F t).re
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧ Continuous (deriv (deriv g)) := by
  intro g
  have ha := hf.analyticOnNhd (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hm (t : ℝ) : |(t : ℂ).im| < s := by simpa using hs
  have h₁ (t : ℝ) : HasDerivAt g (deriv F t).re t :=
    (ha t (hm t)).differentiableAt.hasDerivAt.real_of_complex
  have h₂ (t : ℝ) : HasDerivAt (deriv g) (deriv (deriv F) t).re t := by
    rw [show deriv g = fun u : ℝ => (deriv F u).re from funext fun u => (h₁ u).deriv]
    exact (ha.deriv t (hm t)).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨fun t => (h₁ t).differentiableAt, fun t => (h₂ t).differentiableAt, ?_⟩
  rw [show deriv (deriv g) = fun u : ℝ => (deriv (deriv F) u).re from funext fun u => (h₂ u).deriv]
  exact (show Differentiable ℝ (fun u : ℝ => (deriv (deriv F) u).re) from
    fun t => (ha.deriv.deriv t (hm t)).differentiableAt.hasDerivAt.real_of_complex.differentiableAt).continuous

/-- Both estimates in the proof of bp:generic, including the actual minimum
of the real trace. Positivity, periodicity and holomorphy on any open
strip suffice. No uniqueness or nondegeneracy of the minimum is required. -/
theorem generic_strip_estimates {s : ℝ} {F : ℂ → ℂ}
    (hs : 0 < s)
    (hper : ∀ z : ℂ, |z.im| < s → F (z + 2 * π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hreal : ∀ t : ℝ, (F t).im = 0)
    (hpos : ∀ t : ℝ, 0 < (F t).re) :
    let r := fun t : ℝ => (F t).re
    ∃ m : ℝ, 0 < m ∧ IsLeast (range r) m ∧
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ k : ℕ, 0 < k →
        let f := fun t => exp (-(k : ℝ) * (r t ^ 2 / m ^ 2 - 1))
        (∀ t, 0 < f t ∧ f t ≤ 1) ∧
        c / √(k : ℝ) ≤ angularMean f ∧
        d * angularMean f ≤ angularMean (fun t => f t * cos (k*t) ^ 2) := by
  intro r
  have hrc : Continuous r := (trace_smooth hs hf).1.continuous
  have hrp : Function.Periodic r (2*π) := by
    intro t
    unfold r
    push_cast
    rw [hper _ (by simpa using hs)]
  obtain ⟨u, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le)
    hrc.continuousOn
  let m := r u
  have hm : 0 < m := hpos u
  have hmin' (t : ℝ) : m ≤ r t := by
    obtain ⟨v, hv, he⟩ := hrp.exists_mem_Ico₀ two_pi_pos t
    rw [he]
    exact hmin (Ico_subset_Icc_self hv)
  have hleast : IsLeast (range r) m := by
    refine ⟨⟨u, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hmin' t
  let g := radialPotential r m
  let G := fun z => F z ^ 2 / (m : ℂ) ^ 2 - 1
  have hG : DifferentiableOn ℂ G {z : ℂ | |z.im| < s} :=
    (((hf.pow 2).div_const ((m : ℂ)^2)).sub_const 1)
  have htrace : (fun t : ℝ => (G t).re) = g := by
    funext t
    have he : F t = (r t : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im, hreal])
    have hj : G t = (g t : ℂ) := by
      unfold G g radialPotential
      rw [he]
      push_cast
      rfl
    rw [hj, Complex.ofReal_re]
  have hsmooth := trace_smooth hs hG
  change Differentiable ℝ (fun t : ℝ => (G t).re) ∧
    Differentiable ℝ (deriv (fun t : ℝ => (G t).re)) ∧
    Continuous (deriv (deriv (fun t : ℝ => (G t).re))) at hsmooth
  rw [htrace] at hsmooth
  obtain ⟨hg, hg', hg''⟩ := hsmooth
  have hn (t : ℝ) : 0 ≤ g t :=
    sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hm)).mpr (pow_le_pow_left₀ hm.le (hmin' t) 2))
  have hu : g u = 0 := by
    change m ^ 2 / m ^ 2 - 1 = 0
    rw [div_self (by positivity), sub_self]
  have hgp : Function.Periodic g (2*π) := by
    intro t
    unfold g radialPotential
    rw [hrp t]
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    hg'.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := u) (b := u + 2*π)).exists_bound_of_continuousOn
    hg''.continuousOn
  have hL' : 0 ≤ L := (norm_nonneg _).trans (hL 0 (left_mem_Icc.mpr two_pi_pos.le))
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC u (left_mem_Icc.mpr (by linarith [two_pi_pos])))
  refine ⟨m, hm, hleast, exp (-(C * (2*π)^2)), exp (-(L*π)) / 2,
    by positivity, by positivity, ?_⟩
  intro k hk f
  refine ⟨?_, weight_mass hg hg' hgp hn hu hC' hC hk, weight_oscillation hg hL' hL hk⟩
  intro t
  exact ⟨exp_pos _, exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (hn t))⟩

#print axioms cos_sq_cell
#print axioms weighted_cos_sq_cell
#print axioms weighted_cos_sq_mean
#print axioms quadratic_at_minimum
#print axioms weight_mass
#print axioms weight_oscillation
#print axioms generic_strip_estimates

end Wigner.Strip.Generic
