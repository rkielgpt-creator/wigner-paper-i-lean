module
public import OpposingLowWideChart
public import OpposingLowJointFubini

@[expose] public section

/-! Exact Jacobian and angular constants for the low energy kernel.
The argument uses the unscaled physical energies. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (lowWeight)
open scoped Interval ComplexConjugate
variable {e U V R τ : ℝ} {p : Params}

theorem low_physical_radial (hR : 0 < R) (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V)
    (e t : ℝ) (ℓ : ℕ) :
    retainedRadialGaussian (shearB e) (1/R) τ t 1 U V ℓ =
      sphericalConstant * angularPart (shearB e) (frequency (1/R) τ) (ℓ+1) t U V /
        coeffC (shearB e) (frequency (1/R) τ) t := by
  have hc := damped_C_nonzero (show 0 < shearB e from paperB_pos e) (one_div_pos.mpr hR) hτ t
  have h := zonal_factor hU hV hc ℓ
  have hw : argument (shearB e) (frequency (1/R) τ) t U V =
      coeffC (shearB e) (frequency (1/R) τ) t*(√U:ℂ)*(√V:ℂ) := by
    rw [argument,Real.sqrt_mul hU.le,Complex.ofReal_mul,mul_assoc]
  simp only [retainedRadialGaussian,Complex.ofReal_one,one_mul,one_pow]
  rw [← hw,h,angularPart,diagonal]
  ring

theorem low_chart_time (e : ℝ) (p : Params) (z g : ℝ) :
    (withG p g).time (shearB e) z = angularT (shearB e) (p.q*z) (p.eta*g) := by
  simp only [withG,Params.time,Params.freq,Params.detune,lowRoot,lowRad,angularT]
  congr 2
  ring

theorem low_time_density (hR : 0 < p.R) (hq : 0 < p.q)
    (hU : 0 < U) (hV : 0 < V) (e : ℝ) (j ℓ : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ)
    {z : ℝ} (hz : 0 < z) (g : ℝ) :
    let t := (withG p g).time (shearB e) z
    (p.q*(4*shearB e*(p.q*z)/t*p.eta)) • lowDensity e p.R j χ m ℓ (p.q*z,t) U V =
      sphericalConstant * m (p.q*z,t) * (withG p g).tube e (Complex.ofRealCLM ∘ χ) z *
        (withG p g).scalar e j z *
        angularPart (shearB e) (frequency (1/p.R) (p.q*z)) (ℓ+1) t U V := by
  intro t
  have ht : 0 ≤ t := by unfold t Params.time lowRoot; positivity
  rw [Complex.real_smul,lowDensity,low_physical_radial hR (mul_pos hq hz) hU hV e t ℓ,
    lowWeight,tubeCoordinate,Params.tube,Params.scalar]
  simp only [abs_of_nonneg ht,Function.comp_apply,Complex.ofRealCLM_apply,withG]
  rw [zpow_neg,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast]
  unfold t withG
  push_cast
  simp only [div_eq_mul_inv]
  ring

end Flandrin.OpposingTemporal.Stationary.Low
