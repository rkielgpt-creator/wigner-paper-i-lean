module
public import OpposingLowFixedSynthesis

@[expose] public section

/-! Geometric majorants on arbitrary finite subsets of the actual
two dyadic grids. In particular the detuning grid may be shifted by
any positive real factor R. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set Flandrin.OpposingShell

def gridCost : ℝ := (1-√(1/2:ℝ))⁻¹

theorem gridCost_pos : 0 < gridCost := by
  have h : √(1/2:ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact inv_pos.mpr (sub_pos.mpr h)

theorem grid_geometric (I : Finset ℤ) (n : ℤ → ℕ) (hn : InjOn n (I : Set ℤ))
    (f : ℤ → ℝ) (hf : ∀ i ∈ I, f i ≤ (√(1/2:ℝ))^(n i)) :
    ∑ i ∈ I, f i ≤ gridCost := by
  have h : √(1/2:ℝ) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h₀ := sqrt_nonneg (1/2:ℝ)
  have hl := (summable_geometric_of_lt_one h₀ h).sum_le_tsum (I.image n)
    (fun _ _ => by positivity)
  rw [Finset.sum_image hn,tsum_geometric_of_lt_one h₀ h] at hl
  exact (Finset.sum_le_sum hf).trans hl

theorem sqrt_halves (n : ℕ) : √((1/2:ℝ)^n) = (√(1/2:ℝ))^n := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

theorem dyadic_back {i j : ℤ} (h : i ≤ j) :
    dyadic i = dyadic j * (1/2:ℝ)^(j-i).toNat := by
  rw [dyadic,dyadic,one_div,inv_pow,← zpow_natCast,Int.toNat_of_nonneg (by omega),
    ← zpow_neg,← zpow_add₀ (by norm_num)]
  congr 1
  omega

theorem grid_ratio (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ 0) :
    ∑ i ∈ I, dyadic i ≤ gridCost := by
  refine grid_geometric I (fun i => (0-i).toNat) ?_ dyadic ?_
  · intro i h j h' he
    dsimp only at he
    have := hi i h
    have := hi j h'
    omega
  · intro i h
    rw [dyadic_back (hi i h),show dyadic 0 = 1 by simp [dyadic],one_mul]
    exact pow_le_pow_left₀ (by norm_num) ((Real.le_sqrt (by norm_num) (by norm_num)).mpr
      (by norm_num)) _

theorem grid_short (I : Finset ℤ) (hi : ∀ i ∈ I, i ≤ 5) :
    ∑ i ∈ I, 8*√(dyadic i) ≤ 8*√(dyadic 5)*gridCost := by
  have hl : ∑ i ∈ I, (√(1/2:ℝ))^((5-i).toNat) ≤ gridCost := by
    refine grid_geometric I (fun i => (5-i).toNat) ?_ _ (fun _ _ => le_rfl)
    intro i h j h' he
    dsimp only at he
    have := hi i h
    have := hi j h'
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i h => le_of_eq ?_)
  rw [dyadic_back (hi i h),Real.sqrt_mul (dyadic_pos _).le,sqrt_halves,mul_assoc]

theorem grid_small (R : ℝ) (I : Finset ℤ) (hi : ∀ i ∈ I, R*dyadic i ≤ 1) :
    ∑ i ∈ I, detuneWeight (R*dyadic i) ≤ gridCost := by
  rcases I.eq_empty_or_nonempty with rfl|h
  · exact Finset.sum_empty.trans_le gridCost_pos.le
  let j := I.max' h
  have hj := hi j (I.max'_mem h)
  have hle (i : ℤ) (hi : i ∈ I) : i ≤ j := Finset.le_max' I i hi
  refine grid_geometric I (fun i => (j-i).toNat) ?_ _ ?_
  · intro i hi k hk he
    dsimp only at he
    have := hle i hi
    have := hle k hk
    omega
  · intro i hai
    have hv : R*dyadic i ≤ (1/2:ℝ)^(j-i).toNat := by
      rw [dyadic_back (hle i hai),← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hj
    rw [← sqrt_halves]
    by_cases h₀ : 0 ≤ R*dyadic i
    · exact (div_le_self (sqrt_nonneg _) (le_add_of_nonneg_right h₀)).trans
        (Real.sqrt_le_sqrt hv)
    simp [detuneWeight,Real.sqrt_eq_zero_of_nonpos (not_le.mp h₀).le,Real.sqrt_nonneg]

theorem detuneWeight_inv {x : ℝ} (hx : 0 < x) : detuneWeight x⁻¹ = detuneWeight x := by
  rw [detuneWeight,detuneWeight,Real.sqrt_inv]
  have hsq := Real.sq_sqrt hx.le
  have hs := Real.sqrt_pos.mpr hx
  field_simp
  nlinarith

theorem grid_detuning {R : ℝ} (hR : 0 < R) (I : Finset ℤ) :
    ∑ i ∈ I, detuneWeight (R*dyadic i) ≤ 2*gridCost := by
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => R*dyadic i ≤ 1),two_mul]
  refine add_le_add (grid_small R _ (fun i hi => (Finset.mem_filter.mp hi).2)) ?_
  let J := I.filter (fun i => ¬ R*dyadic i ≤ 1)
  have he (i : ℤ) : R⁻¹*dyadic (-i) = (R*dyadic i)⁻¹ := by simp [dyadic,zpow_neg,mul_comm]
  have hl : ∀ i ∈ J.image Neg.neg, R⁻¹*dyadic i ≤ 1 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [he]
    exact inv_le_one_of_one_le₀ (not_le.mp (Finset.mem_filter.mp hj).2).le
  have hh := grid_small R⁻¹ _ hl
  rw [Finset.sum_image (neg_injective.injOn)] at hh
  refine le_trans (le_of_eq ?_) hh
  apply Finset.sum_congr rfl
  intro i _
  rw [he,detuneWeight_inv (mul_pos hR (dyadic_pos i))]

end Flandrin.OpposingTemporal.Stationary.Low
