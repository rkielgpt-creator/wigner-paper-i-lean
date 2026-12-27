module
public import OpposingRetainedChart

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped Interval

def retainedUVMeasure (W : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0:ℝ) (W^2))).prod (volume.restrict (Ioo (0:ℝ) (W^2)))

/-- Move the harmonic integral inside, then exchange g and z. -/
theorem retainedBand_fubini {F : RetainedBandPoint → ℂ} {G l u W : ℝ}
    (h : Integrable F (retainedBandMeasure G l u W)) :
    (∫ x, F x ∂retainedBandMeasure G l u W) =
      ∫ z in Icc l u, ∫ g in Ioc (-G) G, ∫ p, (∫ θ in Icc (0:ℝ) (2*Real.pi),
        F (θ,g,z,p)) ∂retainedUVMeasure W := by
  let μθ := (volume : Measure ℝ).restrict (Icc 0 (2*Real.pi))
  let μg := (volume : Measure ℝ).restrict (Ioc (-G) G)
  let μz := (volume : Measure ℝ).restrict (Icc l u)
  let μp := retainedUVMeasure W
  let : SFinite μθ := by unfold μθ; infer_instance
  let : SFinite μg := by unfold μg; infer_instance
  let : SFinite μz := by unfold μz; infer_instance
  let : SFinite μp := by unfold μp retainedUVMeasure; infer_instance
  let A (x : ℝ × ℝ × ℝ × ℝ) := ∫ θ, F (θ,x) ∂μθ
  change Integrable F (μθ.prod (μg.prod (μz.prod μp))) at h
  change (∫ x, F x ∂μθ.prod (μg.prod (μz.prod μp))) = _
  have hA : Integrable A (μg.prod (μz.prod μp)) := h.integral_prod_right
  have hM := measurePreserving_prodAssoc μg μz μp
  have hB := hM.integrable_comp_of_integrable hA
  rw [integral_prod_symm F h]
  change (∫ x, A x ∂μg.prod (μz.prod μp)) = _
  exact (hM.integral_comp' A).symm.trans ((integral_prod _ hB).trans
    (integral_prod_symm _ hB.integral_prod_left))

/-- The Gaussian before integration over the four-dimensional
probability sphere, in energies normalized by K = R q². -/
def retainedRadialGaussian (b σ τ t K U V : ℝ) (ℓ : ℕ) : ℂ :=
  let s := frequency σ τ
  let C := (K:ℂ)*coeffC b s t
  (K:ℂ)^2 * Complex.exp (-coeffA b s t*((K*U:ℝ):ℂ)-coeffB b s t*((K*V:ℝ):ℂ)) *
    ((Real.pi:ℂ)^2 * (Real.sqrt U:ℂ) * (Real.sqrt V:ℂ) *
      angularExponentialEigenvalue ℓ (C*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)))

/-- Replacing the probability-sphere eigenvalue by its Fourier
integral leaves a single factor K, and the angular normalization π. -/
theorem retained_harmonic_gaussian {b σ q z U V : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hq : 0 < q) (hz : 0 < z) (hU : 0 < U) (hV : 0 < V)
    (η g : ℝ) (ℓ : ℕ) :
    let t := angularT b (q*z) (η*g)
    let K := q^2/σ
    retainedRadialGaussian b σ (q*z) t K U V ℓ =
      (Real.pi:ℂ)*(K:ℂ)/coeffC b (frequency σ (q*z)) t *
        ∫ θ in Icc (0:ℝ) (2*Real.pi),
          separatedOriginalPhysicalGaussianDot b σ q z η g (↑(ℓ+1:ℕ)) θ U V := by
  intro t K
  let s := frequency σ (q*z)
  let C := coeffC b s t
  let w := ((K:ℂ)*C)*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)
  let D := -coeffA b s t*((K*U:ℝ):ℂ)-coeffB b s t*((K*V:ℝ):ℂ)
  have hK : 0 < K := by unfold K; positivity
  have hs : frequency σ (q*z) ≠ 0 := by
    intro h
    exact hσ.ne' (by simpa [frequency] using congrArg Complex.re h)
  have hC : C ≠ 0 := by
    unfold C s
    rw [separated_coeffC_detuning_dot hb.ne' (mul_pos hq hz).ne' hs]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero two_ne_zero hs)
    intro h
    have h0 : 2*σ*(q*z) = 0 := by
      simpa [pow_two,Complex.mul_im,Complex.mul_re] using congrArg Complex.im h
    exact (by positivity : 0 < 2*σ*(q*z)).ne' h0
  have hK' := Complex.ofReal_ne_zero.mpr hK.ne'
  have hFactor := separatedPhysicalProbability_radial_factor_dot hU hV
    (mul_ne_zero hK' hC) ℓ
  have hPhase (θ : ℝ) :
      separatedOriginalPhysicalGaussianDot b σ q z η g (↑(ℓ+1:ℕ)) θ U V =
      Complex.exp D * angularComplexPhase (ℓ+1) w θ := by
    change Complex.exp (D + C*((K*Real.sqrt U*Real.sqrt V*Real.cos θ:ℝ):ℂ) -
      ((((ℓ+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I) = _
    unfold angularComplexPhase w
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hPhase]
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  dsimp only [retainedRadialGaussian]
  rw [hFactor]
  change (K:ℂ)^2 * Complex.exp D *
    ((Real.pi:ℂ)*(∫ θ in 0..2*Real.pi,angularComplexPhase (ℓ+1) w θ)/((K:ℂ)*C)) =
      (Real.pi:ℂ)*(K:ℂ)/C*(Complex.exp D*(∫ θ in 0..2*Real.pi,angularComplexPhase (ℓ+1) w θ))
  field_simp

#print axioms retainedBand_fubini
#print axioms retained_harmonic_gaussian
end Wigner.Opposing.Tube
