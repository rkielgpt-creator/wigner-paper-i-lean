module
public import RealEndpoint
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# Direct supporting halfplanes for the endpoint harmonic

On the unit circle the difference between u^k and its affine expansion at
1 is bounded by k² ‖u-1‖².  The circular part of the support functional
absorbs the error.  No local-to-global curvature theorem is used.
-/

noncomputable section
namespace Wigner.Strip.Endpoint

open Real Filter Topology
open scoped ComplexConjugate

theorem curvature_small : ∀ᶠ k : ℕ in atTop, (k : ℝ)^2 * amplitude k ≤ 1/8 := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (gt_mem_nhds (show (0:ℝ) < (1/8)^2 by norm_num))] with k hk h
  change (k:ℝ)^4 * (2⁻¹ : ℝ)^k < (1/8)^2 at h
  have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have hd : amplitude k ^ 2 ≤ (2⁻¹:ℝ)^k := by
    unfold amplitude
    rw [Real.sq_sqrt (by positivity), inv_pow, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hs)
  have hz := (mul_le_mul_of_nonneg_left hd (show 0 ≤ (k:ℝ)^4 by positivity)).trans h.le
  have hz' : ((k:ℝ)^2 * amplitude k)^2 ≤ (1/8)^2 := by
    rw [mul_pow, ← pow_mul]
    exact hz
  nlinarith

private theorem power_delta {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    ‖u^k - 1‖ ≤ k * ‖u-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show u^k * u - 1 = (u^k - 1)*u + (u-1) by ring_nf]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu, Nat.cast_succ]
    linarith

private theorem power_remainder {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    ‖u^k - 1 - (k:ℂ)*(u-1)‖ ≤ (k:ℝ)^2 * ‖u-1‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ,
      show u^k*u - 1 - ((k:ℂ)+1)*(u-1) =
        (u^k - 1 - (k:ℂ)*(u-1)) + (u^k - 1)*(u-1) by ring_nf]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h := mul_le_mul_of_nonneg_right (power_delta hu k) (norm_nonneg (u-1))
    linarith only [ih, h, show (0:ℝ) ≤ (k+1:ℝ) * ‖u-1‖^2 by positivity]

/-- The radius written in unit complex directions. -/
def rho (k : ℕ) (a : ℂ) : ℝ := 1 + amplitude k * (a^k).re

def direction (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

theorem direction_unit (t : ℝ) : ‖direction t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem rho_direction (k : ℕ) (t : ℝ) : rho k (direction t) = radius k t := by
  unfold rho direction radius
  rw [← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

theorem direction_eq (z : ℂ) : ‖z‖ • direction z.arg = z := by
  rw [Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem amplitude_le {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8) :
    amplitude k ≤ 1/8 ∧ (k:ℝ)*amplitude k ≤ 1/8 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := le_mul_of_one_le_left (amplitude_pos hk).le hk'
  have h₂ := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ k^2 by nlinarith) (amplitude_pos hk).le
  exact ⟨(h₁.trans h₂).trans hs, h₂.trans hs⟩

private theorem power_re {a : ℂ} (ha : ‖a‖ = 1) (k : ℕ) :
    -1 ≤ (a^k).re ∧ (a^k).re ≤ 1 := by
  apply abs_le.mp
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow, ha, one_pow])

theorem rho_bounds {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8)
    {a : ℂ} (ha : ‖a‖ = 1) : 7/8 ≤ rho k a ∧ rho k a ≤ 9/8 := by
  have hb := (amplitude_le hk hs).1
  have hp := (amplitude_pos hk).le
  unfold rho
  constructor
  · linarith only [hb, mul_le_mul_of_nonneg_left (power_re ha k).1 hp]
  · linarith only [hb, mul_le_mul_of_nonneg_left (power_re ha k).2 hp]

def supportScale (k : ℕ) (a : ℂ) : ℝ :=
  1 + amplitude k * (k+1:ℝ) * (a^k).re

/-- A real linear functional whose support at direction a is ρ(a)². -/
def supporting (k : ℕ) (a z : ℂ) : ℝ :=
  supportScale k a * (conj a*z).re - amplitude k * k * (a^k * (conj a*z)).re

theorem supporting_add (k : ℕ) (a x y : ℂ) :
    supporting k a (x+y) = supporting k a x + supporting k a y := by
  simp only [supporting, mul_add, Complex.add_re]
  ring_nf

theorem supporting_smul (k : ℕ) (a x : ℂ) (t : ℝ) :
    supporting k a (t • x) = t * supporting k a x := by
  simp only [supporting, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring_nf

theorem support_self (k : ℕ) {a : ℂ} (ha : ‖a‖ = 1) :
    supporting k a a = rho k a := by
  have hu : conj a*a = 1 := by rw [Complex.conj_mul', ha]; simp
  rw [supporting, hu, Complex.one_re, mul_one]
  unfold supportScale rho
  ring_nf

private theorem comparison {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8)
    {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    supporting k a b ≤ 2 * rho k a - rho k b := by
  let u := conj a*b
  have hu : ‖u‖ = 1 := by simp [u, ha, hb]
  have hq : ‖u-1‖^2 = 2*(1-u.re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hu,
      Complex.normSq_one, map_one, mul_one]
    ring_nf
  have huv : b^k = a^k * u^k := by
    have he : a * conj a = 1 := by rw [Complex.mul_conj', ha]; simp
    unfold u
    rw [← mul_pow, ← mul_assoc, he, one_mul]
  let E := a^k * (u^k - 1 - (k:ℂ)*(u-1))
  have hE : E.re ≤ (k:ℝ)^2 * (2*(1-u.re)) := by
    apply (Complex.re_le_norm _).trans
    unfold E
    rw [norm_mul, norm_pow, ha, one_pow, one_mul, ← hq]
    exact power_remainder hu k
  have he : supporting k a b = 2 * rho k a - rho k b +
      amplitude k * E.re - supportScale k a * (1-u.re) := by
    change supportScale k a * u.re - amplitude k * k * (a^k*u).re = _
    unfold rho supportScale E
    rw [huv]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
    ring_nf
  have hbase : 3/4 ≤ supportScale k a := by
    have h₁ := amplitude_le hk hs
    have h₂ := mul_le_mul_of_nonneg_left (power_re ha k).1
      (show 0 ≤ amplitude k * (k+1:ℝ) by have := amplitude_pos hk; positivity)
    unfold supportScale
    linarith only [h₁.1, h₁.2, h₂]
  have h₃ : 0 ≤ 1-u.re := sub_nonneg.mpr ((Complex.re_le_norm u).trans hu.le)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hE (amplitude_pos hk).le,
    mul_le_mul_of_nonneg_right hs h₃, mul_le_mul_of_nonneg_right hbase h₃, h₃]

theorem supports_iff {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8) (z : ℂ) :
    ‖z‖ ≤ radius k z.arg ↔ ∀ a : ℂ, ‖a‖ = 1 → supporting k a z ≤ rho k a ^ 2 := by
  let b := direction z.arg
  have hb : ‖b‖ = 1 := direction_unit _
  have he : ∀ a, supporting k a z = ‖z‖ * supporting k a b := by
    intro a
    rw [← supporting_smul, show ‖z‖ • b = z from direction_eq z]
  have hp : 0 < rho k b := by linarith only [(rho_bounds hk hs hb).1]
  rw [← rho_direction]
  constructor
  · intro hr a ha
    rw [he]
    rcases le_total 0 (supporting k a b) with h | h
    · apply (mul_le_mul_of_nonneg_right (show ‖z‖ ≤ rho k b from hr) h).trans
      have h₁ := mul_le_mul_of_nonneg_left (comparison hk hs ha hb) hp.le
      linarith only [h₁, sq_nonneg (rho k a - rho k b)]
    · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h).trans (sq_nonneg _)
  · intro H
    have h := H b hb
    rw [he, support_self k hb, sq] at h
    exact (mul_le_mul_iff_of_pos_right hp).mp h

theorem convex_of_small {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8) :
    Convex ℝ {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  intro x hx y hy c d hc hd hcd
  apply (supports_iff hk hs _).mpr
  intro a ha
  rw [supporting_add, supporting_smul, supporting_smul]
  have h₁ := (supports_iff hk hs x).mp hx a ha
  have h₂ := (supports_iff hk hs y).mp hy a ha
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hc) (mul_le_mul_of_nonneg_left h₂ hd)).trans
  rw [← add_mul, hcd, one_mul]

theorem compact_of_small {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8) :
    IsCompact {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  apply (isCompact_closedBall (0:ℂ) (9/8)).of_isClosed_subset
  · simp_rw [supports_iff hk hs, Set.ofPred_forall]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    unfold supporting
    fun_prop
  · intro z hz
    have h := (rho_bounds hk hs (direction_unit z.arg)).2
    rw [rho_direction] at h
    exact mem_closedBall_zero_iff.mpr (le_trans hz h)

theorem ball_of_small {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8) :
    Metric.closedBall (0:ℂ) (7/8) ⊆ {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  intro z hz
  have h := (rho_bounds hk hs (direction_unit z.arg)).1
  rw [rho_direction] at h
  exact (mem_closedBall_zero_iff.mp hz).trans h

theorem convex_radius : ∀ᶠ k : ℕ in atTop, Convex ℝ {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  exact convex_of_small hk hs

theorem compact_radius : ∀ᶠ k : ℕ in atTop, IsCompact {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  exact compact_of_small hk hs

theorem ball_radius : ∀ᶠ k : ℕ in atTop,
    Metric.closedBall (0:ℂ) (7/8) ⊆ {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  exact ball_of_small hk hs

#print axioms supports_iff
#print axioms convex_radius
#print axioms compact_radius
#print axioms ball_radius

end Wigner.Strip.Endpoint
