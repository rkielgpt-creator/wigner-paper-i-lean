module
public import OpposingCompRowOperator
public import OpposingLowRatioGrid

@[expose] public section

/-! The reciprocal detuning factor offsets the length of the
Fourier interval on either side of the near band. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {s : Params} {e a b c₂ d₂ C : ℝ} {j n : ℕ} {χ : ℝ → ℂ} {H : VAmplitude}
variable {i r k : ℤ}

theorem offBand_decay {ξ : ℝ} (hξ : (offBand a b i k).value ξ ≠ 0) :
    1/(1+|ξ| * dyadic i) ≤ √(dyadic k)*(√(1/2:ℝ))^k.natAbs := by
  have hi := dyadic_pos i
  have hk := dyadic_pos k
  have h₁ : 0 < 1+|ξ| * dyadic i := by positivity
  rw [← sqrt_halves,← sqrt_mul hk.le]
  change _ ≤ √(dyadic k * decay k)
  rcases le_total 0 k with h|h
  · have he : decay k = dyadic (-k) := by simpa [decay] using (decay_eq h)
    rw [he,show dyadic k * dyadic (-k) = 1 by
      unfold dyadic; rw [zpow_neg,mul_inv_cancel₀ (by positivity)] ,sqrt_one]
    exact (div_le_one h₁).mpr (by linarith [mul_nonneg (abs_nonneg ξ) hi.le])
  · have he : decay k = dyadic k := by simpa using (decay_eq h)
    rw [he,← sq,sqrt_sq hk.le,div_le_iff₀ h₁]
    have hx := (offBand_mem.mp hξ).1.1
    rw [show dyadic (i+k) = dyadic i * dyadic k by
      unfold dyadic; rw [zpow_add₀ (by norm_num)] ] at hx
    nlinarith

theorem OffBandFourier.row_bound (h : OffBandFourier e j χ H n s a b i k C)
    (hC : 0 ≤ C) (hr : 0 < s.R) (hq : s.q = dyadic i) (hρ : 0 < s.rho)
    (u ξ : ℝ) (hξ : (offBand a b i k).value ξ ≠ 0) :
    ‖rowFourier (radialBand e j χ H n s) u ξ‖ ≤
      √(inputScale s)/√s.R * (C/(s.rho*s.M^2)) * (√(dyadic k)*(√(1/2:ℝ))^k.natAbs) := by
  have hq' : 0 < s.q := hq.symm ▸ dyadic_pos _
  rw [row_chart hr hq' hρ,norm_mul,Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (h _ _ hξ) (by positivity)).trans ?_
  rw [← div_div C (s.rho*s.M^2),div_eq_mul_one_div (C / (s.rho*s.M^2)),hq,
    mul_assoc (√(inputScale s)/√s.R) (C/(s.rho*s.M^2))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (offBand_decay hξ) (by positivity)) (by positivity)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
