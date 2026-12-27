module
public import WignerOpposingTubeExponentialSpectrumDot
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Literal angular Fourier mean and probability-sphere radial energy
normalization. No spherical harmonic multiplicity is included. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Complex MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace ENNReal

def angularComplexPhase (n:ℕ) (w:ℂ) (θ:ℝ):ℂ :=
  Complex.exp (w*(Real.cos θ:ℂ))*Complex.exp (((-((n:ℝ)*θ):ℝ):ℂ)*Complex.I)

theorem angularComplexPhase_pair (n:ℕ) (w:ℂ) (θ:ℝ):
    angularComplexPhase n w θ+angularComplexPhase n w (2*Real.pi-θ)=
      2*(Complex.exp (w*(Real.cos θ:ℂ))*(Real.cos ((n:ℝ)*θ):ℂ)) := by
  have hx:(n:ℝ)*(2*Real.pi-θ)=(n:ℝ)*(2*Real.pi)-(n:ℝ)*θ:=by ring
  have he (u:ℝ):Complex.exp (((-u:ℝ):ℂ)*Complex.I)=
      (Real.cos u:ℂ)-(Real.sin u:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,
      Complex.ofReal_neg]
    ring
  unfold angularComplexPhase
  simp_rw [he,Real.cos_two_pi_sub,hx,Real.cos_nat_mul_two_pi_sub,Real.sin_nat_mul_two_pi_sub]
  push_cast
  ring

theorem angularBessel_full_complex_mean (n:ℕ) (w:ℂ):
    angularBessel n w=(1/(2*(Real.pi:ℂ)))*(∫ θ in 0..2*Real.pi,angularComplexPhase n w θ) := by
  let F:=angularComplexPhase n w
  let G:=fun θ:ℝ=>Complex.exp (w*(Real.cos θ:ℂ))*(Real.cos ((n:ℝ)*θ):ℂ)
  have hF:Continuous F:=by unfold F angularComplexPhase;fun_prop
  have hF':Continuous (fun θ:ℝ=>F (2*Real.pi-θ)):=hF.comp (by fun_prop)
  have hG:Continuous G:=by unfold G;fun_prop
  have hsub:(∫ θ in 0..Real.pi,F (2*Real.pi-θ))=
      ∫ θ in Real.pi..2*Real.pi,F θ:=by
    simpa only [show 2*Real.pi-Real.pi=Real.pi by ring,sub_zero] using
      intervalIntegral.integral_comp_sub_left (f:=F) (a:=0) (b:=Real.pi) (2*Real.pi)
  have hsum:(∫ θ in 0..2*Real.pi,F θ)=2*(∫ θ in 0..Real.pi,G θ):=by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 Real.pi)
      (hF.intervalIntegrable Real.pi _),←hsub,
      ←intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hF'.intervalIntegrable _ _)]
    simp_rw [show ∀θ,F θ+F (2*Real.pi-θ)=2*G θ from fun θ=>angularComplexPhase_pair n w θ]
    rw [intervalIntegral.integral_const_mul]
  unfold angularBessel
  change (1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,G θ)=_
  rw [hsum]
  have hπ:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr pi_ne_zero
  field_simp [hπ] <;> ring

theorem sphere_area_probability_measure :
    tubeSphereArea=ENNReal.ofReal (2*Real.pi^2) • tubeSphereProb := by
  unfold tubeSphereProb
  rw [smul_smul,←ENNReal.ofReal_mul (by positivity)]
  rw [show (2*Real.pi^2)*(1/(2*Real.pi^2))=1 by field_simp [Real.pi_ne_zero]]
  simp

/-- The manuscript unitary radial energy conversion, r²=u, retains
the exact factor 1/2. Valid as a Bochner substitution, not a formal
Jacobian shorthand. -/
theorem radial_energy_jacobian {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:ℝ→F):
    (∫ r in Ioi (0:ℝ),r^3 • f (r^2))=
      (1/2:ℝ) • (∫ u in Ioi (0:ℝ),u • f u) := by
  have h:=integral_comp_rpow_Ioi_of_pos (g:=fun u:ℝ=>u • f u)
    (p:=2) (by norm_num)
  have he:(∫ r in Ioi (0:ℝ),(2*r^(2-1:ℝ)) • ((r^(2:ℝ)) • f (r^(2:ℝ))))=
      ∫ r in Ioi (0:ℝ),(2:ℝ) • (r^3 • f (r^2)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (2*r^(2-1:ℝ)) • (r^(2:ℝ) • f (r^(2:ℝ))) =
      (2:ℝ) • (r^3 • f (r^2))
    simp only [show (2-1:ℝ)=1 by norm_num,Real.rpow_one,Real.rpow_two,smul_smul]
    congr 1
    ring
  rw [he,integral_smul] at h
  rw [←h,smul_smul]
  norm_num

/-- Probability measure on S³ introduces π√u on each side of the
energy unitary. This yields exactly the manuscript's 2π² I_n(C√uv)/C. -/
theorem probability_radial_harmonic_factor {u v:ℝ} (hu:0<u) (hv:0<v)
    {C:ℂ} (hC:C≠0) (n:ℕ) :
    (Real.pi:ℂ)^2*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)*
      angularExponentialEigenvalue n (C*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)) =
      2*(Real.pi:ℂ)^2*angularBessel (n+1) (C*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ))/C := by
  let w:=C*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)
  have hr:(Real.sqrt u:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 hu).ne'
  have hs:(Real.sqrt v:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 hv).ne'
  have hw:w≠0:=mul_ne_zero (mul_ne_zero hC hr) hs
  have he:2*(Real.pi:ℂ)^2*angularExponentialEigenvalue n w=
      (2*(Real.pi:ℂ))^2*angularBessel (n+1) w/w := by
    unfold angularExponentialEigenvalue
    rw [angularHalfCoefficient_exponential]
    exact angular_exp_eigenvalue_formula n hw
  have hp:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
  have he':angularExponentialEigenvalue n w=2*angularBessel (n+1) w/w := by
    apply (mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp)))
    rw [he]
    ring
  change (Real.pi:ℂ)^2*(Real.sqrt u:ℂ)*(Real.sqrt v:ℂ)*angularExponentialEigenvalue n w=_
  rw [he']
  dsimp [w]
  field_simp [hC,hr,hs] <;> ring

/-- Actual Cartesian R⁴ is the same measured Euclidean space as the
one used for the S³ orthogonal projection. -/
def tubeEuclideanCoordinates : TubeE4 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := by
  rw [←tubeE4_finrank]
  exact (stdOrthonormalBasis ℝ TubeE4).repr

def tubeCartesian (x:Fin 4→ℝ):TubeE4 :=
  tubeEuclideanCoordinates.symm (WithLp.toLp 2 x)

theorem tubeCartesian_measurePreserving :
    MeasurePreserving tubeCartesian (volume:Measure (Fin 4→ℝ)) (volume:Measure TubeE4) :=
  tubeEuclideanCoordinates.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 4))

theorem tubeCartesian_inner (x y:Fin 4→ℝ):
    inner ℝ (tubeCartesian x) (tubeCartesian y) = ∑ i, x i*y i := by
  unfold tubeCartesian
  rw [LinearIsometryEquiv.inner_map_map]
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

#print axioms angularBessel_full_complex_mean
#print axioms sphere_area_probability_measure
#print axioms radial_energy_jacobian
#print axioms probability_radial_harmonic_factor
#print axioms tubeCartesian_measurePreserving
#print axioms tubeCartesian_inner
end Wigner.Opposing.Tube
