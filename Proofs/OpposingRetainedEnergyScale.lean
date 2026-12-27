module
public import OpposingRetainedWeyl

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingTemporal.Stationary.Low
open scoped ENNReal ComplexConjugate

/-- Unitary rescaling of energy variables with positive scale K. -/
def retainedRescale (K : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.sqrt K:ℂ)*f (K*u)

theorem retained_scaled_radius {K : ℝ} (hK : 0 < K) (F : ℝ → ℂ) :
    (∫ r : RetainedRadius, F r ∂Measure.volumeIoiPow 3) =
      ∫ u in Ioi (0:ℝ), (((K^2*u/2:ℝ):ℂ)*F (Real.sqrt (K*u))) := by
  have hx := radial_energy_jacobian (fun u => F (Real.sqrt u))
  have hy := integral_comp_mul_left_Ioi' (fun u => u • F (Real.sqrt u)) 0 hK
  rw [mul_zero] at hy
  rw [← hy] at hx
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const _).real_toNNReal)]
  rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r^3) • F r)]
  refine Eq.trans ?_ (hx.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 := (mem_Ioi.mp hr).le
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr0 _),Real.sqrt_sq hr0]
  · rw [← integral_smul,← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    simp only [Complex.real_smul]
    push_cast
    ring

/-- Jacobian cancellation in the two radial variables. The identity
retains the unitary energy rescaling on both data. -/
theorem retained_weyl_scaled_factor {K U V : ℝ} (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (b σ τ t : ℝ) (M : ℝ × ℝ → ℂ) (ℓ : ℕ) (h g : TubeAngularL2) (v f : ℝ → ℂ) :
    ((K^2*U/2:ℝ):ℂ)*(((K^2*V/2:ℝ):ℂ)*
      retainedWeylRadius b (frequency σ τ) t M ℓ h g v f (Real.sqrt (K*U)) (Real.sqrt (K*V))) =
    (M (K*U,K*V) * ((4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^2)⁻¹ *
      retainedRadialGaussian b σ τ t K U V ℓ *
      (conj (retainedRescale K v U)*retainedRescale K f V)) * inner ℂ h (angularZonalProj ℓ g) := by
  have hk := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hK).ne'
  have hu := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hU).ne'
  have hv := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV).ne'
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq (u : ℝ) (hu : 0 < u) : (Real.sqrt u:ℂ)^2 = (u:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hu.le]
  simp only [retainedWeylRadius,retainedRadialGaussian,radialValue,retainedRescale,
    Real.sq_sqrt (mul_pos hK hU).le,Real.sq_sqrt (mul_pos hK hV).le,map_div₀,map_mul,
    Complex.conj_ofReal]
  simp only [Real.sqrt_mul hK.le]
  push_cast
  rw [show coeffC b (frequency σ τ) t * ((Real.sqrt K:ℂ)*↑(Real.sqrt U)) *
      ((Real.sqrt K:ℂ)*↑(Real.sqrt V)) =
      (K:ℂ)*coeffC b (frequency σ τ) t*↑(Real.sqrt U)*↑(Real.sqrt V) by
    linear_combination coeffC b (frequency σ τ) t*↑(Real.sqrt U)*↑(Real.sqrt V)*hsq K hK]
  field_simp
  rw [show (Real.sqrt K:ℂ)^4=(K:ℂ)^2 by rw [show 4=2*2 from rfl,pow_mul,hsq K hK],hsq U hU,hsq V hV]
  ring

#print axioms retained_scaled_radius
#print axioms retained_weyl_scaled_factor
end Wigner.Opposing.Tube
