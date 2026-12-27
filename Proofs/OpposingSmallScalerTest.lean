module
public import OpposingSmallPositionFourier

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open FixedCount Complex MeasureTheory Filter FourierTransform Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

def frequencyFactor (d : ℕ) (hR : 0 < R) : ℝ :=
  Real.sqrt (jacSpace (scaleFrequency d hR)) * ((Real.sqrt (2*π))^d)⁻¹

theorem scaler_test (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) :
    ∀ᵐ ξ ∂volume, (𝓕 (scaler d hR (f.toLp 2 volume)) : Space (Cart d)) ξ =
      (frequencyFactor d hR:ℂ) * angularIntegral f (scaleFrequency d hR ξ.ofLp) := by
  let A := scaleFrequency d hR
  filter_upwards [scaler_fourier_ae hR (f.toLp 2 volume),
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
      ((spatial_nonsingular A).ae (forward_integral f))] with ξ hx hf
  change forward d (f.toLp 2 volume) (scaleFrequency d hR ξ.ofLp) =
    ((Real.sqrt (2*π):ℂ)^d)⁻¹ * angularIntegral f (scaleFrequency d hR ξ.ofLp) at hf
  rw [hx,hf,frequencyFactor,ofReal_mul,ofReal_inv,ofReal_pow,mul_assoc]

theorem positive_proportion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : ‖x‖ = ‖y‖)
    (he : (a:ℂ) • x = (b:ℂ) • y) : x = y := by
  by_cases hz : y = 0
  · exact (norm_eq_zero.mp (hn.trans (by rw [hz,norm_zero]))).trans hz.symm
  have ht := congrArg norm he
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,hn] at ht
  have hab := mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) ht
  rw [←hab] at he
  have hm := congrArg (fun z : E => (a:ℂ)⁻¹ • z) he
  simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')] using hm

theorem scaler_schwartz (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) :
    scaler d hR (f.toLp 2 volume) = positionScaler d hR (f.toLp 2 volume) := by
  have hp : 0 < positionFactor d hR :=
    mul_pos (Real.sqrt_pos.mpr (jacSpace_pos _)) (inv_pos.mpr (jacSpace_pos _))
  have hf : 0 < frequencyFactor d hR := by
    unfold frequencyFactor
    exact mul_pos (Real.sqrt_pos.mpr (jacSpace_pos _)) (by positivity)
  apply (Lp.fourierTransformₗᵢ (Cart d) ℂ).injective
  apply positive_proportion hp hf (by simp only [LinearIsometryEquiv.norm_map])
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (positionFactor d hR:ℂ)
      (𝓕 (scaler d hR (f.toLp 2 volume)) : Space (Cart d)),
    Lp.coeFn_smul (frequencyFactor d hR:ℂ)
      (𝓕 (positionScaler d hR (f.toLp 2 volume)) : Space (Cart d)),
    scaler_test hR f,positionScaler_fourier hR f] with ξ h₁ h₂ hx hy
  change ((positionFactor d hR:ℂ) • (𝓕 (scaler d hR (f.toLp 2 volume)) : Space (Cart d))) ξ =
    ((frequencyFactor d hR:ℂ) • (𝓕 (positionScaler d hR (f.toLp 2 volume)) : Space (Cart d))) ξ
  rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,hx,hy,smul_eq_mul,smul_eq_mul]
  exact mul_left_comm _ _ _

#print axioms scaler_schwartz
end Flandrin.OpposingCutoff.Small
