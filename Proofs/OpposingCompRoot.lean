module
public import OpposingCompGrid
public import OpposingLowRatioGrid

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {n M κ : ℝ}
def rootCost : ℝ := gridCost + (1-√(√(√(1/2:ℝ))))⁻¹

theorem eighth_lt : √(√(√(1/2:ℝ))) < 1 := by
  rw [Real.sqrt_lt' (by norm_num),one_pow]
  exact fourth_lt

theorem rootCost_pos : 0 < rootCost :=
  add_pos gridCost_pos (inv_pos.mpr (sub_pos.mpr eighth_lt))

theorem root_small (hn : 0 < n) (I : Finset ℤ) (h : ∀ i ∈ I, M*dyadic i ≤ n) :
    ∑ i ∈ I, √(gain n (M*dyadic i)) ≤ gridCost := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · exact Finset.sum_empty.trans_le gridCost_pos.le
  let j := I.max' hi
  have hj := h j (I.max'_mem hi)
  have hle (i : ℤ) (h : i ∈ I) : i ≤ j := Finset.le_max' I i h
  refine grid_geometric I (fun i => (j-i).toNat) ?_ _ ?_
  · intro i hi k hk he
    dsimp only at he
    have := hle i hi
    have := hle k hk
    omega
  · intro i hi
    rw [gain,ite_eq_left (h i hi),dyadic_back (hle i hi),← mul_assoc,← sqrt_halves]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hn,mul_comm _ n]
    exact mul_le_mul_of_nonneg_right hj (by positivity)

theorem root_large (hM : 0 < M) (I : Finset ℤ) (h : ∀ i ∈ I, ¬ M*dyadic i ≤ n) :
    ∑ i ∈ I, √(gain n (M*dyadic i)) ≤ (1-√(√(√(1/2:ℝ))))⁻¹ := by
  have hs := eighth_lt
  rcases I.eq_empty_or_nonempty with rfl|hi
  · exact Finset.sum_empty.trans_le (inv_pos.mpr (sub_pos.mpr hs)).le
  let j := I.min' hi
  have hj := (not_le.mp (h j (I.min'_mem hi))).le
  have hle (i : ℤ) (h : i ∈ I) : j ≤ i := Finset.min'_le I i h
  let k (i : ℤ) := (i-j).toNat
  have he : InjOn k (I : Set ℤ) := by
    intro i hi l hl hk
    have := hle i hi
    have := hle l hl
    unfold k at hk
    omega
  have h₀ := sqrt_nonneg (√(√(1/2:ℝ)))
  have hl := (summable_geometric_of_lt_one h₀ hs).sum_le_tsum (I.image k)
    (fun _ _ => by positivity)
  rw [Finset.sum_image he,tsum_geometric_of_lt_one h₀ hs] at hl
  refine le_trans (Finset.sum_le_sum ?_) hl
  intro i hi
  rw [gain,ite_eq_right (h i hi)]
  have hp : n/(M*dyadic i) ≤ (1/2:ℝ)^k i := by
    rw [div_le_iff₀ (mul_pos hM (dyadic_pos _))]
    refine hj.trans_eq ?_
    rw [dyadic_back (hle i hi)]
    unfold k
    ring
  have hq : √((√(1/2:ℝ))^k i) = (√(√(1/2:ℝ)))^k i := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  have hs' : √((√(√(1/2:ℝ)))^k i) = (√(√(√(1/2:ℝ))))^k i := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  simpa only [sqrt_halves,hq,hs'] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hp))

/-- Uniform for every harmonic order and every offset of the dyadic κ-grid. -/
theorem root_sum (hn : 0 < n) (hM : 0 < M) (I : Finset ℤ) :
    ∑ i ∈ I, √(gain n (M*dyadic i)) ≤ rootCost := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => M*dyadic i ≤ n)]
  exact add_le_add (root_small hn _ (fun _ hi => (Finset.mem_filter.mp hi).2))
    (root_large hM _ (fun _ hi => (Finset.mem_filter.mp hi).2))

def damp (m : ℝ) := √(1/m)

theorem damp_sum (hM : 0 < M) (I : Finset ℤ) (h : ∀ i ∈ I, 1 ≤ M*dyadic i) :
    ∑ i ∈ I, damp (M*dyadic i) ≤ gridCost := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · exact Finset.sum_empty.trans_le gridCost_pos.le
  let j := I.min' hi
  have hj := h j (I.min'_mem hi)
  have hle (i : ℤ) (h : i ∈ I) : j ≤ i := Finset.min'_le I i h
  refine grid_geometric I (fun i => (i-j).toNat) ?_ _ ?_
  · intro i hi k hk he
    dsimp only at he
    have := hle i hi
    have := hle k hk
    omega
  · intro i hi
    rw [← sqrt_halves]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (mul_pos hM (dyadic_pos _))]
    rw [dyadic_back (hle i hi)] at hj
    exact hj.trans_eq (by ring)

def tail (k : ℤ) := (√(√(1/2:ℝ)))^k.natAbs
def tailCost : ℝ := ∑' k : ℤ, tail k
theorem tail_pos (k : ℤ) : 0 < tail k := by unfold tail; positivity
theorem tailCost_nonneg : 0 ≤ tailCost := tsum_nonneg fun i => (tail_pos i).le

theorem tail_sum (I : Finset ℤ) : ∑ k ∈ I, tail k ≤ tailCost := by
  have hs : Summable tail := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h : Summable (fun i : ℕ => (√(√(1/2:ℝ)))^i) :=
      summable_geometric_of_lt_one (by positivity) fourth_lt
    constructor <;> simpa [tail] using h
  exact hs.sum_le_tsum _ (fun i _ => (tail_pos i).le)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

