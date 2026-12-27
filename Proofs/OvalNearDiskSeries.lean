module
public import OvalNearDiskPower
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! A finite geometric sum read in reverse and an infinite geometric tail.
The splitting index is the floor of log(1/δ)/c. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Real

variable {b c δ L M : ℝ} {j N : ℕ} {m f : ℕ → ℂ} {w a : ℂ}

private theorem split_geometric {p q P Q : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hP : 0 ≤ P) (hf : HasSum f a)
    (hl : ∀ k ≤ j, ‖f (j-k)‖ ≤ P * p ^ k)
    (hh : ∀ k : ℕ, ‖f (k + (j+1))‖ ≤ Q * q ^ k) :
    ‖a‖ ≤ P / (1-p) + Q / (1-q) := by
  have hg := (hasSum_geometric_of_lt_one hp hp').mul_left P
  have hs : ‖∑ i ∈ Finset.range (j+1), f i‖ ≤ P / (1-p) := by
    rw [← Finset.sum_range_reflect f, Nat.add_sub_cancel,div_eq_mul_inv,← hg.tsum_eq]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g := fun i => P * p^i) (fun i hi => hl i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans
    exact hg.summable.sum_le_tsum _ (fun i _ => mul_nonneg hP (pow_nonneg hp i))
  have ht := ((hasSum_nat_add_iff' (j+1)).mpr hf).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one hq hq').mul_left Q) hh
  rw [← div_eq_mul_inv] at ht
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ht hs).trans_eq (add_comm _ _))

/-- After inserting the circle radius, the low- and high-frequency bounds
become a growing exponential and a decreasing exponential. -/
private theorem term_expansion {k : ℕ} {D β : ℝ}
    (hw : ‖w‖ = exp (-β)) (hD : 0 ≤ D)
    (hm : ‖m k‖ ≤ D * k) :
    ‖m k / ((k : ℂ) * w ^ k)‖ ≤ D * exp (β*k) := by
  by_cases hk : k = 0
  · simp [hk,hD]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow,hw,Real.exp_neg,inv_pow,
    div_mul_eq_div_div, div_inv_eq_mul,Real.exp_mul_natCast]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hk').mpr hm) (by positivity)

private theorem power_identity (hδ : 0 < δ) (hL : L = log (1/δ))
    (hL' : 0 < L) (hc : 0 < c) (b : ℝ) :
    exp (1/c) * δ ^ (1-b/c) = exp (-L + (b + 1/L)*(L/c)) := by
  have hlog : log δ = -L := by rw [hL,one_div,log_inv,neg_neg]
  rw [Real.rpow_def_of_pos hδ,hlog,← exp_add]
  congr 1
  field_simp
  ring

/-- Explicit bound for the Laurent series at the inner circle with no loss
in the exponent 1-b/c. The start of the exponential bound is a parameter. -/
theorem near_disk_laurent (hb : 0 < b) (hbc : b < c) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hL : L = log (1/δ)) (hL' : 1 ≤ L)
    (hwide : 2/(c-b) ≤ L) (hN : c * N ≤ L)
    (hl : ∀ k, ‖m k‖ ≤ 3 * δ * k)
    (hh : ∀ k : ℕ, N ≤ k → k ≠ 0 → ‖m k‖ ≤ M * √k * exp (-c*k))
    (hw : ‖w‖ = exp (-b-1/L))
    (hf : HasSum (fun k => m k / ((k : ℂ) * w ^ k)) a) :
    ‖a‖ ≤ exp (1/c) * (3 / (1-exp (-b)) + M / (1-exp (-(c-b)/2))) * δ ^ (1-b/c) := by
  let j := ⌊L/c⌋₊
  let D := exp (1/c) * δ ^ (1-b/c)
  let β := b + 1/L
  have hL0 : 0 < L := by linarith
  have hc := hb.trans hbc
  have hD : 0 < D := by unfold D; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hmid : 1 / L ≤ (c-b)/2 := by
    rw [div_le_iff₀ (sub_pos.mpr hbc)] at hwide
    rw [div_le_iff₀ hL0]
    linarith
  have hj : (j : ℝ) ≤ L/c := Nat.floor_le (by positivity)
  have hj' : L/c < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hjN : N ≤ j := Nat.le_floor ((le_div_iff₀' hc).mpr hN)
  have hw' : ‖w‖ = exp (-β) := by rw [hw]; unfold β; ring_nf
  have hD' : D = exp (-L + β * (L/c)) := power_identity hδ hL hL0 hc b
  have hf' := split_geometric (j := j) (p := exp (-b)) (q := exp (-(c-b)/2))
    (P := 3 * D) (Q := M * D)
    (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
    (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)) (by positivity) hf
  suffices ‖a‖ ≤ 3*D / (1-exp (-b)) + M*D / (1-exp (-(c-b)/2)) by
    apply this.trans_eq
    unfold D
    ring
  apply hf'
  · intro k hk
    apply (term_expansion hw' (by positivity) (hl (j - k))).trans
    have he : δ = exp (-L) := by rw [hL,one_div,log_inv,neg_neg,exp_log hδ]
    rw [hD',he,← Real.exp_mul_natCast,mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    rw [Nat.cast_sub hk]
    have hβ' : b ≤ β := le_add_of_nonneg_right (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hj hβ.le,
      mul_le_mul_of_nonneg_right hβ' (Nat.cast_nonneg (α := ℝ) k)]
  · intro k
    let n := k + (j+1)
    have hn : n ≠ 0 := by unfold n; omega
    have hn' : N ≤ n := by unfold n; omega
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hsq : √(n : ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have he : ‖m n‖ ≤ M * exp (-c*n) * n := by
      rw [mul_right_comm]
      exact (hh n hn' hn).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hM) (exp_pos _).le)
    apply (term_expansion hw' (by positivity) he).trans
    rw [hD',← Real.exp_mul_natCast,mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hM
    have hgap : β-c ≤ -(c-b)/2 := by unfold β; linarith
    have hgap' : β-c < 0 := by linarith
    have hj₁ := mul_le_mul_of_nonpos_left hj'.le hgap'.le
    have hj₂ := mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg (α := ℝ) k)
    have hcancel : c * (L / c) = L := by field_simp
    unfold n
    push_cast
    linarith

#print axioms near_disk_laurent
end Wigner.Oval.BoundaryQuotient
