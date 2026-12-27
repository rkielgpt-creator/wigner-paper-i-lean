module
public import OpposingShellTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

def ballMask (X : Type*) [NormedAddCommGroup X] (r : ℝ) : X → ℝ :=
  (Metric.closedBall (0 : X) r).indicator (fun _ => 1)

def mass (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  √(volume.real (Metric.ball (0 : X) 1))

theorem mass_nonneg : 0 ≤ mass X := Real.sqrt_nonneg _

theorem mask_mem (r : ℝ) : MemLp (ballMask X r) 2 volume :=
  memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
    (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem mask_nonneg (r : ℝ) (x : X) : 0 ≤ ballMask X r x := by
  unfold ballMask
  by_cases hx : x ∈ Metric.closedBall (0:X) r
  · rw [Set.indicator_of_mem hx]; exact zero_le_one
  · simp [hx]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem mask_eq_one {r : ℝ} {x : X} (hx : ‖x‖ ≤ r) : ballMask X r x = 1 :=
  Set.indicator_of_mem (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx) _

theorem mask_sq (hd : Module.finrank ℝ X = 4) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : X, ballMask X r x ^ 2) = (r^2*mass X)^2 := by
  have he : (fun x : X => ballMask X r x ^ 2) = ballMask X r := by
    funext x
    unfold ballMask
    by_cases h : x ∈ Metric.closedBall (0:X) r <;> simp [h]
  rw [he,ballMask,integral_indicator measurableSet_closedBall,setIntegral_const,
    smul_eq_mul,mul_one,Measure.addHaar_real_closedBall volume (0:X) hr,hd,
    mul_pow,mass,Real.sq_sqrt measureReal_nonneg]
  ring

theorem ball_input (hd : Module.finrank ℝ X = 4) {r : ℝ} (hr : 0 ≤ r)
    (f : Data X) (h : ∀ᵐ x, f x ≠ 0 → ‖x‖ ≤ r) :
    Integrable (fun x => f x) ∧ (∫ x, ‖f x‖) ≤ (r^2*mass X)*‖f‖ := by
  have hu := mask_mem (X:=X) r
  have hv := (Lp.memLp f).norm
  have he : (fun x => ‖f x‖) =ᵐ[volume] fun x => ballMask X r x * ‖f x‖ := by
    filter_upwards [h] with x hx
    by_cases hz : f x = 0
    · simp [hz]
    · rw [mask_eq_one (hx hz),one_mul]
  constructor
  · exact (hu.integrable_mul hv).mono' (Lp.memLp f).aestronglyMeasurable he.le
  rw [integral_congr_ae he]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume)
    (f:=ballMask X r) (g:=fun x => ‖f x‖) Real.HolderConjugate.two_two
    (ae_of_all _ (mask_nonneg r)) (ae_of_all _ fun x => norm_nonneg _)
    (by simpa using hu) (by simpa using hv)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,mask_sq hd hr,← space_sq,
    Real.sqrt_sq (mul_nonneg (sq_nonneg r) (mass_nonneg (X:=X))),
    Real.sqrt_sq (norm_nonneg f)] using hh

theorem ball_output (hd : Module.finrank ℝ X = 4) {r c : ℝ} (hr : 0 ≤ r)
    (hc : 0 ≤ c) (f : Data X) (h : ∀ᵐ x, ‖f x‖ ≤ c*ballMask X r x) :
    ‖f‖ ≤ c*(r^2*mass X) := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (mul_nonneg (sq_nonneg _) mass_nonneg))
  rw [space_sq,mul_pow,← mask_sq hd hr,← integral_const_mul]
  apply integral_mono_ae (space_integrable f) ((mask_mem r).integrable_sq.const_mul _)
  filter_upwards [h] with x hx
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2

end Flandrin.OpposingShell
