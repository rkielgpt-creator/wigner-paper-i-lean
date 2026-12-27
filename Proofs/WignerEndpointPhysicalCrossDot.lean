module
public import WignerEndpointProperRegionDot
public import WignerEndpointWeightedPrimitiveDot
public import CarrierPhysical
public import CarrierMixedDensity

@[expose] public section

/-! Paper I (3.1) for two distinct position centers in the actual physical
Wigner transform. Centered modulation convention is exactly that of
EntireCarrier. The lag shift produces the indispensable exp(-i Δ p)
factor; no phase is omitted. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Wigner.Oval Wigner.Fock
open scoped Classical ComplexConjugate SchwartzMap
set_option maxHeartbeats 1600000

def endpointFiberDot (D : Set ℝ) (f : ℝ → ℝ) (q : ℝ) : Set ℝ :=
  if q∈D then Iio (f q) else univ

theorem endpointFiber_measurable_dot (D : Set ℝ) (f : ℝ → ℝ) (q : ℝ) :
    MeasurableSet (endpointFiberDot D f q) := by
  unfold endpointFiberDot
  split <;> simp

theorem endpointRegion_fiber_dot (D : Set ℝ) (f : ℝ → ℝ) (q p : ℝ) :
    Complex.mk q p∈endpointProperRegionDot D f ↔ p∈endpointFiberDot D f q := by
  by_cases hq : q∈D <;> simp [endpointProperRegionDot,endpointFiberDot,hq]

/-- Reuse the author's exact arbitrary-center midpoint theorem at the
new alignment pin 5b236fb3. The parameters of centeredCarrier are
σ² times physical momenta, so that conversion is explicit. -/
theorem endpointCenteredWigner_shift_dot {σ : ℝ} (hσ : 0<σ)
    (x d m n q p : ℝ) :
    wignerLp 1 (centeredCarrier σ (x+d/2) m)
      (centeredCarrier σ (x-d/2) n) (Complex.mk q p) =
    endpointPhaseDot d p *
      wignerLp 1 (centeredCarrier σ x m) (centeredCarrier σ x n) (Complex.mk q p) := by
  have h := modPacket_midpoint hσ (x+d/2) (m/σ^2) (x-d/2) (n/σ^2) q p
  rw [modPacket_toLp,modPacket_toLp,
    show σ^2*(m/σ^2)=m by field_simp [hσ.ne'],
    show σ^2*(n/σ^2)=n by field_simp [hσ.ne'],
    show x+d/2-(x-d/2)=d by ring,
    show ((x+d/2)+(x-d/2))/2=x by ring] at h
  rw [h]
  unfold Wigner.Fock.oscillation endpointPhaseDot
  congr 2
  push_cast
  ring

/-- The centered Gaussian evaluation itself, independent of the region. -/
theorem endpointCenteredDensity_dot {σ : ℝ} (hσ : 0<σ) (M x l q p : ℝ) :
    wignerLp 1 (centeredCarrier σ x (σ^2*(l+M))) (centeredCarrier σ x (σ^2*(l-M)))
      (Complex.mk q p) =
    (π:ℂ)⁻¹ * (exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((q-x:ℝ):ℂ)) := by
  have ha : ((√(√(π*σ^2)))⁻¹) * ((√(√(π*σ^2)))⁻¹) = (√(π*σ^2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
  have ht := Complex.ofReal_ne_zero.mpr (show √(π*σ^2) ≠ 0 by positivity)
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [mul_add,mul_sub]
  simp only [centeredCarrier, dite_eq_left hσ]
  rw [wignerLp_smul,Complex.conj_ofReal,← Complex.ofReal_mul,ha,flatGaussianWave_wigner]
  dsimp only
  rw [flatGaussian_wigner (pow_pos hσ 2),Complex.ofReal_exp,mul_assoc (π:ℂ)⁻¹,
    ← Complex.exp_add, ← mul_assoc]
  congr 1
  · rw [Complex.ofReal_inv]
    field_simp
  · congr 1
    push_cast
    field_simp
    ring

def endpointCrossDensityDot (σ M x l d q p : ℝ) : ℂ :=
    endpointPhaseDot d p*
      ((π:ℂ)⁻¹*(exp (-((q-x)^2/σ^2)-σ^2*(p-l)^2):ℂ)*
      Complex.exp (2*Complex.I*M*(q-x:ℝ)))

theorem endpointCenteredCrossDensity_dot {σ : ℝ} (hσ : 0<σ) (M x l d q p : ℝ) :
    wignerLp 1 (centeredCarrier σ (x+d/2) (σ^2*(l+M)))
      (centeredCarrier σ (x-d/2) (σ^2*(l-M))) (Complex.mk q p) =
    endpointCrossDensityDot σ M x l d q p := by
  rw [endpointCenteredWigner_shift_dot hσ,endpointCenteredDensity_dot hσ]
  rfl

theorem endpointCrossDensity_norm_dot (σ M x l d q p : ℝ) :
    ‖endpointCrossDensityDot σ M x l d q p‖=
      π⁻¹*exp (-((q-x)^2/σ^2)-σ^2*(p-l)^2) := by
  rw [endpointCrossDensityDot,norm_mul,endpointPhase_norm_dot,one_mul,
    norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le,Real.norm_of_nonneg (exp_pos _).le,Complex.norm_exp]
  simp [Complex.mul_re]

theorem endpointPhysicalCrossPair_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) {σ : ℝ} (hσ : 0<σ)
    (M x l d : ℝ) :
    (∫ z in endpointProperRegionDot D f,
      wignerLp 1 (centeredCarrier σ (x+d/2) (σ^2*(l+M)))
        (centeredCarrier σ (x-d/2) (σ^2*(l-M))) z) =
        ∫ q : ℝ,∫ p in endpointFiberDot D f q,endpointCrossDensityDot σ M x l d q p := by
  let W := wignerLp 1 (centeredCarrier σ (x+d/2) (σ^2*(l+M)))
    (centeredCarrier σ (x-d/2) (σ^2*(l-M)))
  obtain ⟨u,hu⟩ := centeredCarrier_schwartz σ (x+d/2) (σ^2*(l+M))
  obtain ⟨v,hv⟩ := centeredCarrier_schwartz σ (x-d/2) (σ^2*(l-M))
  have hW : Integrable W := by
    unfold W
    rw [← hu,← hv]
    exact plane_wigner_integrable one_pos u v
  let S := endpointProperRegionDot D f
  have hm : MeasurableSet S := endpointProperRegion_measurable_dot hD hf
  let g := S.indicator W
  have hg : Integrable g := hW.indicator hm
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hi : Integrable (fun p : ℝ × ℝ => g (Complex.mk p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using
      mp.integrable_comp_of_integrable hg
  rw [← integral_indicator hm]
  change (∫ z : ℂ,g z) = _
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  change (∫ p : ℝ × ℝ,g (Complex.mk p.1 p.2) ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← integral_indicator (endpointFiber_measurable_dot D f q)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change S.indicator W (Complex.mk q p) =
    (endpointFiberDot D f q).indicator (endpointCrossDensityDot σ M x l d q) p
  by_cases h : p∈endpointFiberDot D f q
  · rw [Set.indicator_of_mem ((endpointRegion_fiber_dot D f q p).mpr h),
      Set.indicator_of_mem h]
    exact endpointCenteredCrossDensity_dot hσ M x l d q p
  · rw [Set.indicator_of_notMem (fun h' => h ((endpointRegion_fiber_dot D f q p).mp h')),
      Set.indicator_of_notMem h]

#print axioms endpointCenteredWigner_shift_dot
#print axioms endpointCenteredDensity_dot
#print axioms endpointCenteredCrossDensity_dot
#print axioms endpointCrossDensity_norm_dot
#print axioms endpointPhysicalCrossPair_dot
end Wigner.NegativeCorrection
