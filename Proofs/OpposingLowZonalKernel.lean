module
public import OpposingLowZonalFactor

@[expose] public section

/-! Direct angular action of the physical low shell on each S³ zonal
projection before integrating the input energy. The mixed coefficient
C is retained in the angular exponential. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open scoped ContDiff Interval Topology

variable {u v : ℝ} {s : Params}

def cartesianScalar (e : ℝ) (j : ℕ) (s : Params) (z : ℝ) : ℂ :=
  tubeWeight e (1/s.R) (s.q*z) (s.time (shearB e) z) s.R j *
  (((4*shearB e*s.q^2*z/s.time (shearB e) z:ℝ):ℂ) *
    ((4:ℂ)*Real.pi*shearB e*frequency (1/s.R) (s.q*z))^(-2:ℤ)) * (s.eta:ℂ)

def zonalIntegrand (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude)
    (s : Params) (u v z g : ℝ) (f : TubeAngularL2) : TubeAngularL2 :=
  let β := shearB e
  let ξ := frequency (1/s.R) (s.q*z)
  let t := (withG s g).time β z
  (H ((v/inputScale s,z,u/s.R),g) * (withG s g).tube e χ z *
    cartesianScalar e j (withG s g) z * Complex.exp (diagonal β ξ t u v) *
    ((Real.pi:ℂ)^2*(√u:ℂ)*(√v:ℂ))) • (angularExponentialOperator (argument β ξ t u v) f)

def zonalBand (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude)
    (s : Params) (u v : ℝ) (f : TubeAngularL2) :=
  ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, zonalIntegrand e j χ H s u v z g f

theorem zonal_integrand (hR : 0 < s.R) (hq : 0 < s.q) (hu : 0 < u) (hv : 0 < v)
    (e : ℝ) (j l : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (f : TubeAngularL2)
    (z g : ℝ) (hz : 0 < z) :
    zonalIntegrand e j χ H s u v z g (angularZonalProj l f) =
      (sphericalConstant * (H ((v/inputScale s,z,u/s.R),g) * (withG s g).tube e χ z *
        (withG s g).scalar e j z *
        angularPart (shearB e) (frequency (1/s.R) (s.q*z)) (l+1)
          ((withG s g).time (shearB e) z) u v)) • angularZonalProj l f := by
  let t := (withG s g).time (shearB e) z
  have hC := damped_C_nonzero (zero_lt_one.trans_le (shear_pos e))
    (one_div_pos.mpr hR) (mul_pos hq hz) t
  have he : (withG s g).scalar e j z =
      cartesianScalar e j (withG s g) z / coeffC (shearB e) (frequency (1/s.R) (s.q*z)) t := by
    unfold Params.scalar cartesianScalar
    rw [← mul_div_assoc _ ((withG s g).eta:ℂ)]
    rfl
  unfold zonalIntegrand
  dsimp only
  rw [angularExponentialOperator_projection,smul_smul,mul_assoc _ ((Real.pi:ℂ)^2*(√u:ℂ)*(√v:ℂ)),
    zonal_factor hu hv hC l,he,angularPart]
  congr 1
  ring

theorem zonal_band_action (hR : 0 < s.R) (hq : 0 < s.q) (hu : 0 < u) (hv : 0 < v)
    (e : ℝ) (j l : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (f : TubeAngularL2) :
    zonalBand e j χ H s u v (angularZonalProj l f) =
      radialBand e j χ H (l+1) s u v • angularZonalProj l f := by
  rw [zonalBand,radialBand,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_smul_const]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
  dsimp only
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_smul_const]
  apply intervalIntegral.integral_congr
  intro g _
  exact zonal_integrand hR hq hu hv e j l χ H f z g ((by norm_num : (0:ℝ) < 1/2).trans_le hz.1)

end Flandrin.OpposingTemporal.Stationary.Low
