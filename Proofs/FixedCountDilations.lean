module
public import FixedCountRay
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! # From radial counts to a volume estimate by finitely many dilations -/
noncomputable section
namespace Flandrin.FixedCount.Radial
open MeasureTheory Set Filter

variable {ι : Type*} [Fintype ι]

theorem real_preimage_smul {s : Set (ι → ℝ)} (hs : MeasurableSet s) {r : ℝ} (hr : 0 < r) :
    volume.real ((fun x : ι → ℝ => r • x) ⁻¹' s) =
      (r ^ Fintype.card ι)⁻¹ * volume.real s := by
  have hm : Measurable (fun x : ι → ℝ => r • x) := by fun_prop
  rw [measureReal_def,← Measure.map_apply hm hs,Measure.map_addHaar_smul _ hr.ne',
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),Module.finrank_pi,abs_of_pos (by positivity)]
  rfl

def cube (ι : Type*) : Set (ι → ℝ) := Icc (fun _ => -2) (fun _ => 2)

theorem cube_volume (ι : Type*) [Fintype ι] :
    volume.real (cube ι) = 4 ^ Fintype.card ι := by
  rw [cube,measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  norm_num

omit [Fintype ι] in
theorem cube_lower {s : Set (ι → ℝ)} (hs : s ⊆ cube ι)
    {r : ℝ} (hr : 1 ≤ r) : ((fun x : ι → ℝ => r • x) ⁻¹' s) ⊆ cube ι := by
  intro x hx
  have h (i : ι) : |x i| ≤ 2 := by
    have he : |r * x i| ≤ 2 := abs_le.mpr ⟨(hs hx).1 i,(hs hx).2 i⟩
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hr)] at he
    exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans he
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem measure_count_le {N : ℕ} {c : Set (ι → ℝ)} (hc : volume c ≠ ⊤)
    (s : ℕ → Set (ι → ℝ)) (hs : ∀ i, MeasurableSet (s i))
    (hs' : ∀ i ∈ Finset.range N, s i ⊆ c) {B : ℝ}
    (hb : ∀ x, (∑ i ∈ Finset.range N, (s i).indicator (fun _ => (1:ℝ)) x) ≤ B) :
    ∑ i ∈ Finset.range N, volume.real (s i) ≤ volume.real c * B := by
  let f := fun i => (s i).indicator (fun _ => (1:ℝ))
  have hi (i : ℕ) (_hi : i ∈ Finset.range N) : IntegrableOn (f i) c :=
    (integrableOn_const hc).indicator (hs i)
  have he (i : ℕ) (hi' : i ∈ Finset.range N) : volume.real (s i) = ∫ x in c, f i x := by
    unfold f
    rw [setIntegral_indicator (hs i),inter_eq_right.mpr (hs' i hi'),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [Finset.sum_congr rfl he,← integral_finsetSum _ hi]
  exact (integral_mono (integrable_finsetSum _ hi) (integrableOn_const hc)
    hb).trans_eq (setIntegral_const B)

theorem volume_count {N J : ℕ} {s : Set (ι → ℝ)} (hs : MeasurableSet s) (hsc : s ⊆ cube ι)
    (r : ℕ → ℝ) (hr : ∀ i ∈ Finset.range N, r i ∈ Icc 1 2)
    (hc : ∀ x, (∑ i ∈ Finset.range N, s.indicator (fun _ => (1:ℝ)) (r i • x)) ≤ 2^J) :
    (N:ℝ) * volume.real s ≤ 8 ^ Fintype.card ι * 2^J := by
  let S := fun i => (fun x : ι → ℝ => r i • x) ⁻¹' s
  have hm (i : ℕ) : MeasurableSet (S i) := hs.preimage (by fun_prop)
  have hp := measure_count_le (N := N) (c := cube ι) isCompact_Icc.measure_lt_top.ne S hm
    (fun i h => cube_lower hsc (hr i h).1) (B := 2^J) (by
      intro x
      refine le_trans (le_of_eq ?_) (hc x)
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : r i • x ∈ s
      · exact (Set.indicator_of_mem (show x ∈ S i from h) _).trans (Set.indicator_of_mem h (fun _ => (1:ℝ))).symm
      · exact (Set.indicator_of_notMem (show x ∉ S i from h) _).trans (Set.indicator_of_notMem h _).symm)
  rw [cube_volume] at hp
  have hlo (i : ℕ) (hi : i ∈ Finset.range N) :
      volume.real s ≤ 2 ^ Fintype.card ι * volume.real (S i) := by
    have hr' := zero_lt_one.trans_le (hr i hi).1
    rw [show S i = _ from rfl,real_preimage_smul hs hr',← mul_assoc]
    exact le_mul_of_one_le_left measureReal_nonneg (by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hr'.le (hr i hi).2 _)
  calc
    _ = ∑ _i ∈ Finset.range N, volume.real s := by simp
    _ ≤ ∑ i ∈ Finset.range N, 2 ^ Fintype.card ι * volume.real (S i) :=
      Finset.sum_le_sum hlo
    _ = 2 ^ Fintype.card ι * ∑ i ∈ Finset.range N, volume.real (S i) :=
      (Finset.mul_sum ..).symm
    _ ≤ 2 ^ Fintype.card ι * (4 ^ Fintype.card ι * 2^J) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow];norm_num

#print axioms volume_count
end Flandrin.FixedCount.Radial
