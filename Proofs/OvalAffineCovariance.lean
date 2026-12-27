module
public import OvalWaveDilation
public import PlaneChart

@[expose] public section

/-! Physical Wigner covariance under translation, rotation and reciprocal
axis scaling at unit Planck scale. Only the input wave is transported. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

/-- Weyl displacement as two modulated reflections. -/
def waveTranslate (h : ℝ) (w : ℂ) : WaveSpace →ₗᵢ[ℂ] WaveSpace :=
  (parityIsometry h (w.re/2) (w.im/2)).comp (parityIsometry h 0 0)

theorem waveTranslate_ae (h : ℝ) (w : ℂ) (f : WaveSpace) :
    ⇑(waveTranslate h w f) =ᵐ[volume]
      fun x => conj (oscillation h w.im (x-w.re/2)) * f (x-w.re) := by
  have he := (Measure.measurePreserving_sub_left volume (2*(w.re/2))).quasiMeasurePreserving
    |>.ae_eq_comp (parity_ae h 0 0 f)
  filter_upwards [parity_ae h (w.re/2) (w.im/2) (parityIsometry h 0 0 f), he]
    with x hx hy
  change parityIsometry h (w.re/2) (w.im/2) (parityIsometry h 0 0 f) x = _
  change parityIsometry h 0 0 f (2*(w.re/2)-x) = parityWave h 0 0 f (2*(w.re/2)-x) at hy
  rw [hx,parityWave,hy,parityWave,
    show 2*0-(2*(w.re/2)-x) = x-w.re by ring]
  simp [oscillation,show w.im/2 * (2*(x-w.re/2)) = w.im*(x-w.re/2) by ring]

private theorem waveTranslate_phase (h a b p q y : ℝ) :
    oscillation h (b+p) y * conj (oscillation h b (a+q+y/2-a/2)) *
      oscillation h b (a+q-y/2-a/2) = oscillation h p y := by
  simp only [oscillation, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem wignerLp_waveTranslate (h : ℝ) (w : ℂ) (f g : WaveSpace) (z : ℂ) :
    wignerLp h (waveTranslate h w f) (waveTranslate h w g) (w+z) =
      wignerLp h f g z := by
  rw [wignerLp, wigner_ae _ _ _ (waveTranslate_ae h w f) (waveTranslate_ae h w g),
    wignerLp,wigner,wigner,Complex.add_re,Complex.add_im]
  apply congrArg (fun t : ℂ => (2 * (π:ℂ) * h)⁻¹ * t)
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul, starRingEnd_self_apply,
    show w.re+z.re+y/2-w.re = z.re+y/2 by ring,
    show w.re+z.re-y/2-w.re = z.re-y/2 by ring,
    ← waveTranslate_phase h w.re w.im z.im z.re y]
  ring

/-- The real symplectic map (q,p) ↦ (s q,p/s). -/
def phaseSqueeze (s : ℝ) (z : ℂ) : ℂ := ⟨s*z.re, s⁻¹*z.im⟩

variable {s : ℝ} (hs : 0 < s)

include hs in
theorem phaseSqueeze_preserving : MeasurePreserving (phaseSqueeze s) volume volume := by
  let S := Prod.map (fun q : ℝ => s • q) (fun p : ℝ => s⁻¹ • p)
  have hm : MeasurePreserving S volume volume := by
    constructor
    · unfold S
      fun_prop
    rw [Measure.volume_eq_prod]
    unfold S
    rw [← Measure.map_prod_map _ _ (measurable_const_smul s) (measurable_const_smul s⁻¹),
      Measure.map_addHaar_smul _ hs.ne', Measure.map_addHaar_smul _ (inv_ne_zero hs.ne'),
      Module.finrank_self, pow_one, pow_one, inv_inv, abs_of_pos hs, abs_of_pos (inv_pos.mpr hs),
      Measure.prod_smul_right, Measure.prod_smul_left, smul_smul, ← ENNReal.ofReal_mul hs.le,
      mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_smul]
  have h := Complex.volume_preserving_equiv_real_prod
  exact (h.symm Complex.measurableEquivRealProd).comp (hm.comp h)

include hs in
theorem phaseSqueeze_injective : Function.Injective (phaseSqueeze s) := by
  intro z w h
  exact Complex.ext (mul_left_cancel₀ hs.ne' (congrArg Complex.re h))
    (mul_left_cancel₀ (inv_ne_zero hs.ne') (congrArg Complex.im h))

include hs in
theorem wignerLp_waveSqueeze (f g : WaveSpace) (z : ℂ) :
    wignerLp 1 (waveDilation hs f) (waveDilation hs g) z =
      wignerLp 1 f g (phaseSqueeze s z) := by
  let H := fun y => oscillation 1 (s⁻¹*z.im) y * f (s*z.re+y/2) * conj (g (s*z.re-y/2))
  have he (y : ℝ) :
      oscillation 1 z.im y * ((√s:ℂ)*f (s*(z.re+y/2))) *
        conj ((√s:ℂ)*g (s*(z.re-y/2))) = (s:ℂ) * H (s*y) := by
    have he' : oscillation 1 (s⁻¹*z.im) (s*y) = oscillation 1 z.im y := by
      rw [oscillation,oscillation,mul_mul_mul_comm,inv_mul_cancel₀ hs.ne',one_mul]
    unfold H
    rw [he',map_mul,Complex.conj_ofReal,show s*(z.re+y/2) = s*z.re + s*y/2 by ring,
      show s*(z.re-y/2) = s*z.re - s*y/2 by ring]
    have hsq : (√s:ℂ)^2 = s := by rw [← Complex.ofReal_pow,Real.sq_sqrt hs.le]
    linear_combination (norm := ring) (oscillation 1 z.im y * f (s*z.re+s*y/2) *
      conj (g (s*z.re-s*y/2))) * hsq
  rw [wignerLp,wigner_ae _ _ _ (waveDilation_ae hs f) (waveDilation_ae hs g),wignerLp,
    wigner,wigner]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left H s,abs_of_pos (inv_pos.mpr hs),
    Complex.real_smul,← mul_assoc (s:ℂ),← Complex.ofReal_mul,mul_inv_cancel₀ hs.ne',
    Complex.ofReal_one,one_mul]
  rfl

/-- Place a symplectic chart at w with horizontal axis in direction t. -/
def affinePhase (w : ℂ) (t s : ℝ) (z : ℂ) : ℂ :=
  w + planeRotation t (phaseSqueeze s z)

include hs in
theorem affinePhase_preserving (w : ℂ) (t : ℝ) :
    MeasurePreserving (affinePhase w t s) volume volume :=
  (measurePreserving_add_left volume w).comp
    ((planeRotation t).measurePreserving.comp (phaseSqueeze_preserving hs))

include hs in
theorem affinePhase_embedding (w : ℂ) (t : ℝ) :
    MeasurableEmbedding (affinePhase w t s) :=
  (affinePhase_preserving hs w t).measurable.measurableEmbedding (fun _ _ h =>
    phaseSqueeze_injective hs ((planeRotation t).injective (add_left_cancel h)))

/-- Transport the wave to the image of the affine chart. -/
def affineWave (w : ℂ) (t : ℝ) (f : WaveSpace) : WaveSpace :=
  waveTranslate 1 w ((oscillatorRotation (h := 1) zero_lt_one t).symm
    ((waveDilation hs).symm f))

theorem affineWave_norm (w : ℂ) (t : ℝ) (f : WaveSpace) :
    ‖affineWave hs w t f‖ = ‖f‖ := by
  simp [affineWave]

theorem wignerLp_affineWave (w : ℂ) (t : ℝ) (f g : WaveSpace) (z : ℂ) :
    wignerLp 1 (affineWave hs w t f) (affineWave hs w t g) (affinePhase w t s z) =
      wignerLp 1 f g z := by
  rw [affineWave,affineWave,affinePhase,wignerLp_waveTranslate]
  change wignerLp 1 _ _ (circleMap 0 1 t * phaseSqueeze s z) = _
  rw [← wignerLp_covariance zero_lt_one,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,← wignerLp_waveSqueeze hs,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem affineWave_integral (w : ℂ) (t : ℝ) (f g : WaveSpace) (K : Set ℂ) :
    (∫ z in K, wignerLp 1 (affineWave hs w t f) (affineWave hs w t g) z) =
      ∫ z in (affinePhase w t s) ⁻¹' K, wignerLp 1 f g z := by
  rw [← (affinePhase_preserving hs w t).setIntegral_preimage_emb (affinePhase_embedding hs w t)]
  simp_rw [wignerLp_affineWave]

#print axioms wignerLp_waveTranslate
#print axioms phaseSqueeze_preserving
#print axioms wignerLp_waveSqueeze
#print axioms wignerLp_affineWave
#print axioms affineWave_integral
end Wigner.Fock
