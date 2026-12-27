module
public import FixedCountCubicCost
public import FixedCountKernel
@[expose] public section
/-! Column normalization for the exact truncated scalar integral. Limiting
the scale by the upper truncation also handles all zero columns. -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator WignerPaperIFixedEuler.Augmented
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem choose_scale (v w U : ℝ) (hU : 0 < U) :
    ∃ s : ℝ, 0 < s ∧ s^2*v ≤ 1 ∧ s^3*w ≤ 1 ∧
      (1 < U/s → s^2*v = 1 ∨ s^3*w = 1) := by
  let f (s : ℝ) := max (s^2*v) (s^3*w)
  rcases le_or_gt (f U) 1 with h|h
  · exact ⟨U,hU,(le_max_left _ _).trans h,(le_max_right _ _).trans h,
      fun he => False.elim (by simp [div_self hU.ne'] at he)⟩
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hU.le hc.continuousOn
    (show (1:ℝ) ∈ Icc (f 0) (f U) from ⟨by simp [f],h.le⟩)
  have hp : 0 < s := lt_of_le_of_ne hs.1 (fun hz => by subst s; simp [f] at he)
  exact ⟨s,hp,(le_max_left _ _).trans he.le,(le_max_right _ _).trans he.le,fun _ => by
    rw [← he]
    exact (max_choice _ _).imp Eq.symm Eq.symm⟩

omit [Fintype ι] in
theorem scale_tensor (T : ι → ι → ι → ℝ) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 ≤ T i i i)
    (hb : ∀ i j k, |T i j k| ≤ (T i i i * T j j j * T k k k) ^ (1/3:ℝ))
    (hc : ∀ i, s i^3 * T i i i ≤ 4) (i j k : ι) :
    |tensorScale s T i j k| ≤ 4 := by
  have hil := ht i
  have hjl := ht j
  have hkl := ht k
  have hi := hs i
  have hj := hs j
  have hk := hs k
  have hl := hb i j k
  rw [one_div,Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)] at hl
  norm_num at hl
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp
  rw [tensorScale,abs_mul,abs_of_pos (show 0 < s i * s j * s k by positivity),mul_pow]
  calc
    _ ≤ (s i * s j * s k)^3 * (T i i i * T j j j * T k k k) := by gcongr
    _ = (s i^3*T i i i) * (s j^3*T j j j) * (s k^3*T k k k) := by ring
    _ ≤ 4 * 4 * 4 := by gcongr <;> apply hc
    _ = _ := by norm_num

omit [Fintype ι] in
theorem normalize (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ) (U : ι → ℝ)
    (ht : ∀ i, 0 ≤ T i i i)
    (hb : ∀ i j k, |T i j k| ≤ (T i i i * T j j j * T k k k) ^ (1/3:ℝ))
    (ha : ∀ i j, 0 ≤ a i j) (hE : ∀ i, 1 ≤ E i) (hU : ∀ i, 0 < U i) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ Normal (tensorScale s T) E (rowScale s a) (U/s) := by
  choose s hs hv hw he using fun j =>
    choose_scale (columnSq a j) (cubicWeight E a (T j j j) j) (U j) (hU j)
  refine ⟨s,hs,hE,fun i j => mul_nonneg (hs j).le (ha i j),?_,?_,?_,?_,?_⟩
  · intro i
    exact mul_nonneg (mul_nonneg (mul_nonneg (hs i).le (hs i).le) (hs i).le) (ht i)
  · apply scale_tensor T s hs ht hb
    intro i
    have h0 : 0 ≤ ∑ j, E j * (a j i)^3 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans (hE j)) (pow_nonneg (ha j i) _)
    have hi := hw i
    unfold cubicWeight at hi
    linarith only [hi,mul_nonneg (pow_nonneg (hs i).le 3) h0]
  · intro j
    rw [column_scale]
    exact hv j
  · intro j
    rw [weight_scale]
    exact hw j
  · intro j hj
    rw [column_scale,weight_scale]
    exact he j hj

#print axioms normalize
end Flandrin.FixedCount.Difference
