module
public import GenericStripSigned
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section
namespace Wigner.Oval
open Real Set Metric MeasureTheory
open scoped NNReal

private theorem sqrt_area_bounded {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : K ⊆ closedBall 0 R) :
    √(volume.real K/(2*π)) ≤ R := by
  have hV := measureReal_mono (μ := volume) h measure_closedBall_lt_top.ne
  rw [Measure.real,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR,ENNReal.coe_toReal,NNReal.coe_real_pi] at hV
  apply Real.sqrt_le_iff.mpr
  refine ⟨hR,(div_le_iff₀ (by positivity)).mpr ?_⟩
  change (volume K).toReal ≤ _
  nlinarith only [hV,mul_nonneg pi_pos.le (sq_nonneg R)]

private theorem HasRadialMask.subset_closedBall_of_le {K : Set ℂ} {p : ℝ → ℝ}
    (hK : HasRadialMask K p) {R : ℝ} (hR : 0 ≤ R) (h : ∀ t, p t ≤ R) :
    K ⊆ closedBall 0 R := by
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_cases hz0 : z = 0
  · simpa [hz0] using hR
  · have hc : circleMap 0 ‖z‖ z.arg ∈ K := by rwa [circleMap_zero_norm_arg]
    exact ((hK.2 z.arg ‖z‖ (norm_pos_iff.mpr hz0)).mp hc).trans (h z.arg)

/-- A common physical area estimate for both high-mode perturbations. -/
theorem HasRadialMask.generic_perturbation_area {K : Set ℂ} {r : ℝ → ℝ}
    {k : ℕ} (hk : 0 < k) {m M η z : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hmx : ∀ t, r t ≤ M) (hηm : η ≤ m) (hz : |z| ≤ η)
    (hmask : HasRadialMask K (fun t => √((k:ℝ)/m^2)*(r t + z*cos ((k:ℝ)*t)))) :
    1 + √(volume.real K/(2*π)) ≤ (1 + (M+m)/m)*√(k:ℝ) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  let T := (k:ℝ)/m^2
  have hR : 0 ≤ √T*(M+m) := by positivity
  have hRp : ∀ t, √T*(r t + z*cos ((k:ℝ)*t)) ≤ √T*(M+m) := by
    intro t
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have hcos : z*cos ((k:ℝ)*t) ≤ η := calc
      _ ≤ |z*cos ((k:ℝ)*t)| := le_abs_self _
      _ ≤ η := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans
          (by simpa using hz)
    linarith only [hmx t,hcos,hηm]
  have harea := sqrt_area_bounded hR (hmask.subset_closedBall_of_le hR hRp)
  have he : √T*(M+m) = (M+m)/m*√(k:ℝ) := by
    unfold T
    rw [sqrt_div hkR.le, sqrt_sq_eq_abs, abs_of_pos hm]
    ring
  rw [he] at harea
  have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hsk : 1 ≤ √(k:ℝ) := by simpa using sqrt_le_sqrt h1
  linarith only [harea,hsk]

#print axioms HasRadialMask.generic_perturbation_area

end Wigner.Oval
