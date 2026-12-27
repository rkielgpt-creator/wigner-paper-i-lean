module
public import OpposingCompRowPlancherel

@[expose] public section

/-! The Fourier transform of the Riesz vector of a scalar row.
The conjugate reverses the Fourier sign, leaving a positive wave. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {s : Params} {e a b c₂ d₂ C : ℝ} {j n : ℕ} {χ : ℝ → ℂ} {H : VAmplitude}
variable {i r k : ℤ}

def OffBandFourier (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ)
    (s : Params) (a b : ℝ) (i k : ℤ) (C : ℝ) : Prop :=
  ∀ U ξ : ℝ, (offBand a b i k).value ξ ≠ 0 →
    ‖∫ W, radialKernel e j χ H n s U W * wave (2*π*ξ*inputScale s*W)‖ ≤
      C/(s.rho*s.M^2*(1+|ξ| * s.q))

theorem row_chart (hr : 0 < s.R) (hq : 0 < s.q) (hρ : 0 < s.rho)
    (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (u ξ : ℝ) :
    rowFourier (radialBand e j χ H n s) u ξ =
      (↑(√(inputScale s)/√s.R):ℂ) *
        ∫ W, radialKernel e j χ H n s (u/s.R) W * wave (2*π*ξ*inputScale s*W) := by
  have hi : 0 < inputScale s := by unfold inputScale; positivity
  let F := fun v => radialBand e j χ H n s u v * wave (2*π*ξ*v)
  have h : (∫ W, F (inputScale s * W)) = (inputScale s)⁻¹ • ∫ v, F v := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hi)]
  have he : rowFourier (radialBand e j χ H n s) u ξ =
      (inputScale s:ℂ) * ∫ W, F (inputScale s * W) := by
    rw [h,Complex.real_smul,Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hi.ne')]
    rfl
  rw [he,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with W
  simp only [F,radial_chart hr hq hρ,mul_div_cancel₀ _ hr.ne',mul_assoc,Complex.ofReal_div]
  have hj : (↑(√(inputScale s)):ℂ)^2 = (↑(inputScale s):ℂ) := by
    rw [← Complex.ofReal_pow,sq_sqrt hi.le]
  have hR : (↑(√s.R):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hr).ne'
  field_simp
  rw [hj,mul_assoc,mul_comm]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
