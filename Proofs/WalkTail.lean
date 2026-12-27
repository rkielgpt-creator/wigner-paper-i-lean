module
public import WalkCoefficientBound
public import WalkFirst
public import WalkRatio
public import WalkCriterion

@[expose] public section

/-!
# Truncation at the odd degree 2n²+1 on the actual geometric law

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 123-137 at bbef314e. We reuse the geometric summation
from WalkTruncation after the gamma estimate on every consecutive term.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

theorem gammaBound_decay (n i : ℕ) :
    gammaBound n (i + (2*n^2+2)) ≤ 1 / (2:ℝ)^(n^2) / 2 / 2^i := by
  induction i with
  | zero => simpa using gammaBound_first n
  | succ i ih =>
    rw [Nat.succ_add, pow_succ (2:ℝ) i, div_mul_eq_div_div]
    exact (gammaBound_step n (i+(2*n^2+2)) (by omega)).trans (by gcongr)

variable {K : Set ℂ}

theorem walk_tail (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π) (n : ℕ) :
    |expAverage hk n - geometricTest (walkLaw K) n| ≤ 1 / (2:ℝ)^(n^2) := by
  let a (k : ℕ) := (n : ℝ)^k * walkCoeff K k
  let m := 2*n^2+2
  have hs := expAverage_series hk hK (Nat.cast_nonneg n)
  have he : expAverage hk n - geometricTest (walkLaw K) n = ∑' i, a (i+m) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m]
    exact add_sub_cancel_left (geometricTest (walkLaw K) n) (∑' i, a (i+m))
  have hb (i : ℕ) : ‖a (i+m)‖ ≤ 1 / (2:ℝ)^(n^2) / 2 / 2^i :=
    (coefficient_gamma hk hK n _).trans (gammaBound_decay n i)
  have hg := hasSum_geometric_two' (1 / 2 ^ (n ^ 2))
  have ha := hg.summable.of_nonneg_of_le (fun i => norm_nonneg (a (i+m))) hb
  rw [he, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum hb hg.summable).trans hg.tsum_eq.le)

theorem walk_sandwich (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {n : ℕ} (hn : 0 < n) :
    expAverage hk n / 2 ≤ geometricTest (walkLaw K) n ∧
    geometricTest (walkLaw K) n ≤ expAverage hk n * 2 := by
  have hh : 1 / (2 : ℝ)^(n^2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by positivity))
  have hs := abs_le.mp ((walk_tail hk hK n).trans hh)
  have ho := one_le_expAverage hk hK (Nat.cast_nonneg n)
  constructor <;> linarith

theorem walkTest_pos (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {n : ℕ} (hn : 0 < n) : 0 < geometricTest (walkLaw K) n :=
  lt_of_lt_of_le (half_pos (zero_lt_one.trans_le (one_le_expAverage hk hK (Nat.cast_nonneg n))))
    (walk_sandwich hk hK hn).1

#print axioms walk_tail
#print axioms walkTest_pos
end Wigner.Walk
