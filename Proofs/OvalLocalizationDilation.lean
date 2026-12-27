module
public import OvalWaveDilation
public import OvalSpectrum

@[expose] public section

/-! Exact covariance under positive dilation. The Wigner argument has phase
exp(-i p y/h), and the plane uses R times both real coordinates. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate Pointwise

variable {R : ℝ} (hR : 0 < R) {K : Set ℂ} (hk : IsCompact K)

private theorem oscillation_scale (R p y : ℝ) :
    oscillation ((R^2)⁻¹) p y = oscillation 1 (R*p) (R*y) := by
  unfold Wigner.Fock.oscillation
  rw [div_inv_eq_mul,div_one,
    show p*y*R^2 = R*p*(R*y) by ring]

include hR in
private theorem wigner_dilate (f g : ℝ → ℂ) (q p : ℝ) :
    wigner ((R^2)⁻¹) (fun x => (√R:ℂ)*f (R*x)) (fun x => (√R:ℂ)*g (R*x)) q p =
      (R:ℂ)^2 * wigner 1 f g (R*q) (R*p) := by
  let H := fun y => oscillation 1 (R*p) y * f (R*q+y/2) * conj (g (R*q-y/2))
  have he (y : ℝ) :
      oscillation ((R^2)⁻¹) p y * ((√R:ℂ)*f (R*(q+y/2))) *
        conj ((√R:ℂ)*g (R*(q-y/2))) = (R:ℂ) * H (R*y) := by
    unfold H
    rw [oscillation_scale, map_mul, Complex.conj_ofReal,
      show R*(q+y/2) = R*q + R*y/2 by ring, show R*(q-y/2) = R*q - R*y/2 by ring]
    have hs : (√R:ℂ)^2 = R := by rw [← Complex.ofReal_pow,Real.sq_sqrt hR.le]
    linear_combination (norm := ring) (oscillation 1 (R*p) (R*y) * f (R*q+R*y/2) *
      conj (g (R*q-R*y/2))) * hs
  rw [wigner,wigner]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left H R,
    abs_of_pos (inv_pos.mpr hR), Complex.real_smul, ← mul_assoc (R:ℂ),
    ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
  unfold H
  push_cast
  simp only [mul_inv_rev, inv_inv, mul_one, mul_assoc]

/-- Exact cross-Wigner dilation for arbitrary L² waves. -/
theorem wignerLp_waveDilation (f g : WaveSpace) (z : ℂ) :
    wignerLp ((R^2)⁻¹) (waveDilation hR f) (waveDilation hR g) z =
      (R:ℂ)^2 * wignerLp 1 f g (R • z) := by
  rw [wignerLp, wigner_ae _ _ _ (waveDilation_ae hR f) (waveDilation_ae hR g),
    wigner_dilate hR, wignerLp, Complex.smul_re, Complex.smul_im]
  rfl

theorem localization_dilation_inner (f g : WaveSpace) :
    inner ℂ (waveDilation hR g)
      (localization (h := (R^2)⁻¹) (by positivity) hk (waveDilation hR f)) =
      inner ℂ g (localization (h := 1) zero_lt_one (hk.smul R) f) := by
  have hdim : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  rw [localization_inner, localization_inner]
  simp_rw [wignerLp_waveDilation hR]
  rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume (wignerLp 1 f g) K hR,
    hdim, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), Complex.ofReal_one, one_mul]

/-- Unitary equivalence of the two localization operators, with no convexity
or boundary assumptions. -/
theorem localization_dilation :
    (waveDilation hR).conjStarAlgEquiv (localization (h := 1) zero_lt_one (hk.smul R)) =
      localization (h := (R^2)⁻¹) (by positivity) hk := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  let D := waveDilation hR
  obtain ⟨u,rfl⟩ := D.surjective f
  obtain ⟨v,rfl⟩ := D.surjective g
  change inner ℂ (D v) (D.conjStarAlgEquiv _ (D u)) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, D.symm_apply_apply, D.inner_map_map]
  exact (localization_dilation_inner hR hk u v).symm

theorem localization_dilation_spectrum :
    spectrum ℂ (localization (h := 1) zero_lt_one (hk.smul R)) =
      spectrum ℂ (localization (h := (R^2)⁻¹) (by positivity) hk) := by
  rw [← localization_dilation hR hk, AlgEquiv.spectrum_eq (waveDilation hR).conjStarAlgEquiv]

theorem localization_dilation_excess :
    localizationExcess (h := 1) zero_lt_one (hk.smul R) =
      localizationExcess (h := (R^2)⁻¹) (by positivity) hk := by
  have he := congrArg (fun S : Set ℂ => (algebraMap ℝ ℂ) ⁻¹' S)
    (localization_dilation_spectrum hR hk)
  simp only [spectrum.preimage_algebraMap] at he
  rw [localizationExcess, localizationExcess, he]

#print axioms wignerLp_waveDilation
#print axioms localization_dilation_inner
#print axioms localization_dilation
#print axioms localization_dilation_spectrum
#print axioms localization_dilation_excess
end Wigner.Oval
