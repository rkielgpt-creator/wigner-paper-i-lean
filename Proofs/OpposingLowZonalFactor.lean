module
public import OpposingLowPhysicalSum
public import WignerOpposingTubeAngularRadialNormalizationDot

@[expose] public section

/-! Match the exact probability-sphere spectrum to the physical low
kernel. A zonal projection of degree l gives harmonic index l+1. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {u v β σ τ : ℝ}

theorem harmonicI_bessel (n : ℕ) (w : ℂ) : harmonicI n w = angularBessel n w := by
  rw [angularBessel_full_complex_mean,harmonicI,one_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  rw [angularComplexPhase,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem damped_C_nonzero (hb : 0 < β) (hσ : 0 < σ) (hτ : 0 < τ) (t : ℝ) :
    coeffC β (frequency σ τ) t ≠ 0 := by
  rw [mixed_detuning_exact hb.ne' hτ.ne']
  have hw : frequency σ τ ≠ 0 := by
    intro h
    have ht := congrArg Complex.im h
    simp [frequency] at ht
    exact hτ.ne' ht
  refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero (by norm_num) hw)
  intro h
  have ht := congrArg Complex.im h
  simp [pow_two,hσ.ne',hτ.ne'] at ht

theorem zonal_factor (hu : 0 < u) (hv : 0 < v) {β : ℝ} {ξ : ℂ} {t : ℝ}
    (hC : coeffC β ξ t ≠ 0) (l : ℕ) :
    (Real.pi:ℂ)^2*(√u:ℂ)*(√v:ℂ)*
      angularExponentialEigenvalue l (argument β ξ t u v) =
      sphericalConstant * harmonicI (l+1) (argument β ξ t u v) / coeffC β ξ t := by
  have hw : argument β ξ t u v = coeffC β ξ t*(√u:ℂ)*(√v:ℂ) := by
    rw [argument,Real.sqrt_mul hu.le,Complex.ofReal_mul,mul_assoc]
  have hs : sphericalConstant = 2*(Real.pi:ℂ)^2 := by
    unfold sphericalConstant
    push_cast
    ring
  rw [hs,harmonicI_bessel,hw,probability_radial_harmonic_factor hu hv hC l]

end Flandrin.OpposingTemporal.Stationary.Low
