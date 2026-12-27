module
public import OvalNearDiskRipple
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Exact prefactors for the normalized ripples. The radial width divided
by exp(-ak) tends to two. The strip norm divided by exp((b-a)k) tends
to one half. The ratio at every forbidden exponent tends to infinity. -/
noncomputable section
namespace Wigner.Oval.Ripple
open Real Set Filter Topology

variable {a b α : ℝ}

private theorem decay (ha : 0 < a) :
    Tendsto (fun k : ℕ => exp (-a*k)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos ha))

private theorem factor (a b : ℝ) (k : ℕ) :
    stripSize a b k = exp ((b-a)*k) * ((1 + exp (-b*k))^2 / (2 * (1 - exp (-a*k)))) := by
  have he : 1 + cosh (k*b) = exp (b*k) * (1 + exp (-b*k))^2 / 2 := by
    rw [cosh_eq, mul_comm (k:ℝ), neg_mul, exp_neg]
    have hn := (exp_pos (b*k)).ne'
    field_simp
    ring
  rw [stripSize,amplitude, he,show (b-a)*k = b*k+ -a*k by ring,exp_add, div_mul_eq_div_div]
  ring

theorem thickness_asymptotic (ha : 0 < a) :
    Tendsto (fun k => thickness a k / exp (-a*k)) atTop (𝓝 2) := by
  have hd := (tendsto_const_nhds (x := (2:ℝ))).div
    (tendsto_const_nhds.sub (decay ha) (a := (1:ℝ))) (by norm_num)
  rw [sub_zero,div_one] at hd
  apply hd.congr'
  filter_upwards with k
  dsimp only [Pi.div_apply,thickness,amplitude]
  symm
  rw [div_eq_iff (exp_pos _).ne']
  ring

theorem stripSize_asymptotic (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun k => stripSize a b k / exp ((b-a)*k)) atTop (𝓝 (1/2)) := by
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).add (decay hb) |>.pow 2).div
    (((tendsto_const_nhds (x := (1:ℝ))).sub (decay ha)).const_mul 2) (by norm_num)
  norm_num at hd
  apply hd.congr'
  filter_upwards with k
  dsimp only [Pi.div_apply]
  rw [factor,mul_div_cancel_left₀ _ (exp_pos _).ne', neg_mul, neg_mul]

theorem thickness_tendsto_zero (ha : 0 < a) :
    Tendsto (thickness a) atTop (𝓝 0) := by
  have hd := (thickness_asymptotic ha).mul (decay ha)
  simpa only [mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] using hd

theorem stripSize_tendsto_zero (hb : 0 < b) (hba : b < a) :
    Tendsto (stripSize a b) atTop (𝓝 0) := by
  have he : Tendsto (fun k : ℕ => exp ((b-a)*k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hba))
  have hd := (stripSize_asymptotic (hb.trans hba) hb).mul he
  simpa only [mul_zero,div_mul_cancel₀ _ (exp_pos _).ne'] using hd

/-- Leading constant at the true exponential scale of the ratio. -/
theorem ratio_asymptotic (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    Tendsto (fun k => stripSize a b k / thickness a k ^ α / exp ((b-a+a*α)*k))
      atTop (𝓝 ((1/2) / 2^α)) := by
  have hr := (stripSize_asymptotic ha hb).div
    ((thickness_asymptotic ha).rpow_const (p := α) (Or.inl two_ne_zero)) (by positivity)
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  dsimp only [Pi.div_apply]
  rw [Real.div_rpow (thickness_pos ha hk).le (exp_pos _).le,
    ← Real.exp_mul, show (b-a+a*α)*k = (b-a)*k - (-a*k)*α by ring, exp_sub]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem ratio_tendsto_atTop (ha : 0 < a) (hb : 0 < b) (h : 0 < b-a+a*α) :
    Tendsto (fun k => stripSize a b k / thickness a k ^ α) atTop atTop := by
  have he : Tendsto (fun k : ℕ => exp ((b-a+a*α)*k)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)
  have hr := (ratio_asymptotic ha hb α).pos_mul_atTop (by positivity) he
  simpa only [div_mul_cancel₀ _ (exp_pos _).ne'] using hr

/-- Choose the decay rate strictly above the critical width. -/
theorem choose_rate {c : ℝ} (hc : 0 < c) (hα : 1 - b/c < α) :
    ∃ a : ℝ, c < a ∧ 0 < b-a+a*α := by
  have h : 0 < b-c+c*α := by
    have he := (lt_div_iff₀ hc).mp (show 1-α < b/c by linarith)
    linarith
  have ht : Tendsto (fun x => b-x+x*α) (𝓝[>] c) (𝓝 (b-c+c*α)) :=
    (show Continuous (fun x : ℝ => b-x+x*α) by fun_prop).continuousWithinAt
  exact ((show ∀ᶠ x in 𝓝[>] c, c < x from self_mem_nhdsWithin).and
    (ht.eventually_const_lt h)).exists

#print axioms thickness_asymptotic
#print axioms stripSize_asymptotic
#print axioms ratio_asymptotic
#print axioms ratio_tendsto_atTop
#print axioms choose_rate

end Wigner.Oval.Ripple
