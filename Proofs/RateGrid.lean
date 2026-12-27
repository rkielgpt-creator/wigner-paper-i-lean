module
public import MehlerSeries
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
A large term of the weighted Mehler series. A second tilt pays for a
summable majorant without any probability or signed series argument.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Filter Topology Wigner.Strip

variable {t s d ε a b p : ℝ}

def tiltAction (t s : ℝ) := pair (decay.E t) (decay.E s)

def normalizer (t s : ℝ) := (π^2*(1-decay.E t * decay.E s))⁻¹

def tiltWeight (t s R : ℝ) (i : ℕ × ℕ) :=
  exp (-2*(t*i.1+s*i.2)) * ‖cross 1 R i.1 i.2‖^2

theorem normalizer_pos (ht : 0 < t) (hs : 0 < s) : 0 < normalizer t s :=
  inv_pos.mpr (mul_pos (sq_pos_of_pos pi_pos)
    (sub_pos.mpr (decay.product_below_one (add_pos ht hs))))

theorem tiltWeight_sum (ht : 0 < t) (hs : 0 < s) (R : ℝ) :
    HasSum (tiltWeight t s R) (normalizer t s * exp (-2*tiltAction t s*R^2)) := by
  have h := cross_mehler_series (decay.pos t) (decay.pos s).le
    (decay.product_below_one (add_pos ht hs)) zero_lt_one (R:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_one,mul_one] at h
  unfold normalizer tiltAction pair
  rw [show -2*((1-decay.E t)*(1-decay.E s)/(1-decay.E t*decay.E s))*R^2 =
    -(2*R^2)*((1-decay.E t)*(1-decay.E s)/(1-decay.E t*decay.E s)) by ring,
    mul_comm,←div_eq_mul_inv]
  apply h.congr_fun
  intro i
  unfold tiltWeight
  change _ = exp (-2*t)^i.1 * exp (-2*s)^i.2 * _
  rw [←exp_natCast_mul,←exp_natCast_mul,←exp_add]
  congr 2
  ring

theorem tiltWeight_le (ht : 0 < t) (hs : 0 < s) (R : ℝ) (i : ℕ × ℕ) :
    tiltWeight t s R i ≤ normalizer t s * exp (-2*tiltAction t s*R^2) :=
  le_hasSum (tiltWeight_sum ht hs R) i (fun _ _ => by unfold tiltWeight;positivity)

theorem tiltWeight_shift (t s p q R : ℝ) (i : ℕ × ℕ) :
    tiltWeight p q R i =
      exp (-2*((p-t)*i.1+(q-s)*i.2))*tiltWeight t s R i := by
  unfold tiltWeight
  rw [←mul_assoc,←exp_add]
  congr 2
  ring

private theorem grid_geom (hd : 0 < d) :
    HasSum (fun i : ℕ × ℕ => exp (-2*(d*i.1+d*i.2))) ((1-exp (-2*d))⁻¹ ^ 2) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-2*d)).le
    (exp_lt_one_iff.mpr (by linarith only [hd]))
  have hnn : 0 ≤ (fun n : ℕ => exp (-2*d)^n) := fun _ => pow_nonneg (exp_pos _).le _
  have h := hg.mul hg (hg.summable.mul_of_nonneg hg.summable hnn hnn)
  rw [sq]
  refine h.congr_fun ?_
  intro i
  rw [←exp_natCast_mul,←exp_natCast_mul,←exp_add]
  congr 1
  ring

theorem grid_exponential (hab : a < b) (hp : 0 < p) (q : ℝ) :
    ∀ᶠ R : ℝ in atTop, q * exp (a*R^2) < p * exp (b*R^2) := by
  have ht : Tendsto (fun R : ℝ => exp ((b-a)*R^2)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).const_mul_atTop
      (sub_pos.mpr hab))
  filter_upwards [ht.eventually_gt_atTop (q/p)] with R hR
  rw [div_lt_iff₀ hp,sub_mul,exp_sub,div_mul_eq_mul_div,lt_div_iff₀ (exp_pos _)] at hR
  rwa [mul_comm p]

/-- One term of the physical Mehler sum has the full exponential rate. -/
theorem exists_large_weight (ht : 0 < t) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ i : ℕ × ℕ,
      exp (-2*(tiltAction t s+ε)*R^2) < tiltWeight t s R i := by
  have hcon : ContinuousAt (fun d : ℝ => tiltAction (t+d) (s+d)) 0 := by
    have hn : ContinuousAt (fun d : ℝ => (1-exp (-2*(t+d)))*(1-exp (-2*(s+d)))) 0 := by
      fun_prop
    have hd : ContinuousAt (fun d : ℝ => (1-exp (-2*(t+d))*exp (-2*(s+d)))) 0 := by
      fun_prop
    exact hn.div hd (by
      change 1 - decay.E (t+0)*decay.E (s+0) ≠ 0
      simpa only [add_zero] using
        (sub_pos.mpr (decay.product_below_one (add_pos ht hs))).ne')
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, tiltAction (t+d) (s+d) < tiltAction t s+ε :=
    hcon.continuousWithinAt.eventually (gt_mem_nhds (by simpa using
      (lt_add_of_pos_right (tiltAction t s) hε)))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and he).exists
  have hd0 : 0 < d := hd
  have hu := add_pos ht hd0
  have hv := add_pos hs hd0
  have hg := grid_geom hd0
  have hh : -2*(tiltAction t s+ε) < -2*tiltAction (t+d) (s+d) :=
    by linarith only [hd']
  filter_upwards [grid_exponential hh (normalizer_pos hu hv) ((1-exp (-2*d))⁻¹ ^ 2)]
    with R hR
  by_contra! hsmall
  have hsum := tiltWeight_sum hu hv R
  have hb := hg.mul_right (exp (-2*(tiltAction t s+ε)*R^2))
  apply hR.not_ge
  rw [← hsum.tsum_eq,← hb.tsum_eq]
  refine hsum.summable.tsum_le_tsum ?_ hb.summable
  intro i
  rw [tiltWeight_shift t s,add_sub_cancel_left,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (hsmall i) (exp_pos _).le

#print axioms tiltWeight_sum
#print axioms exists_large_weight
end Wigner.Fock.Rate
