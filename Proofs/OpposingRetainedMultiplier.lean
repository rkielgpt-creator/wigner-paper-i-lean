module
public import OpposingShellAssembly

@[expose] public section

/-! A smooth annular Q at frequency q√M, realized both by the
physical Fourier operator and the normalized Schwartz multiplier. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real ContDiff

variable {M q u v : ℝ}

theorem annular_smooth (u v ε : ℝ) :
    ContDiff ℝ ∞ (normalizedSymbol (d:=4) (annularMask u v) ε) := by
  have h : ContDiff ℝ ∞ (fun ξ : Four => (2*π*√(paperB ε)) • ξ) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp ((annularMask u v).smooth.comp (h.norm_sq (𝕜:=ℝ)))

theorem annular_compact (u ε : ℝ) (hv : 0 < v) :
    HasCompactSupport (normalizedSymbol (d:=4) (annularMask u v) ε) := by
  apply HasCompactSupport.intro
    (isCompact_closedBall (0:Four) (2*v/(2*π*√(paperB ε))))
  intro ξ hξ
  have h := paperB_pos ε
  have ht : 0 < 2*π*√(paperB ε) := by positivity
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hξ
  have hg : 2*v ≤ ‖(2*π*√(paperB ε)) • ξ‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm (2*π*√(paperB ε))]
    exact ((div_lt_iff₀ ht).mp hξ).le
  rw [normalizedSymbol,annularMask_outer u hv hg,Complex.ofReal_zero]

def outputProfile (u ε : ℝ) (hv : 0 < v) : 𝓢(Four,ℂ) :=
  (annular_compact u ε hv).toSchwartzMap (annular_smooth u v ε)

def outputProjection (ε M q u v : ℝ) :=
  transform 4 ε (annularPosition u v M q)

theorem outputProjection_frequency (hM : 0 < M) (hq : 0 < q)
    (u ε : ℝ) (hv : 0 < v) (f : Space Four) :
    ∀ᵐ ξ, (𝓕 (normalized (scaler 4 hM) (outputProjection ε M q u v) f) : Space Four) ξ =
      outputProfile u ε hv ((M*q)⁻¹ • ξ) * (𝓕 f : Space Four) ξ := by
  let U := scaler 4 hM
  let g := U.symm f
  let A := scaleFrequency 4 hM
  let w := (annularMask u v).physical 4 (q*√M)
  let T := transform 4 ε w.position
  have hgf : scaler 4 hM g = f := U.apply_symm_apply f
  have h₀ := scaler_fourier_ae hM g
  rw [hgf] at h₀
  have h₁ := scaler_fourier_ae hM (T g)
  have h₂ := (PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.ae
    ((spatial_nonsingular A).ae (w.transformed_position ε g))
  filter_upwards [h₀,h₁,h₂] with ξ hξ hη h
  change forward 4 (T g) (A ξ.ofLp) =
    (w.fn (√(paperB ε) • A ξ.ofLp):ℂ) * forward 4 g (A ξ.ofLp) at h
  change (𝓕 (scaler 4 hM (T g)) : Space Four) ξ =
    normalizedSymbol (annularMask u v) ε ((M*q)⁻¹ • ξ) * (𝓕 f : Space Four) ξ
  unfold A w at h
  rw [hη,hξ,h,symbol_match _ hM hq ε,mul_left_comm]

theorem outputProjection_column (hM : 0 < M) (hq : 0 < q)
    (u ε : ℝ) (hv : 0 < v) {f : Four → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hf : MemLp f 2) (hg : MemLp (multiplier (outputProfile u ε hv) (M*q)⁻¹ f) 2) :
    normalized (scaler 4 hM) (outputProjection ε M q u v) (hf.toLp f) = hg.toLp _ := by
  apply (Lp.fourierTransformₗᵢ Four ℂ).injective
  apply Lp.ext
  filter_upwards [outputProjection_frequency hM hq u ε hv (hf.toLp f),lp_fourier hi hf,
    lp_fourier (multiplier_integrable (outputProfile u ε hv) _ hc hi) hg] with ξ h h₁ h₂
  change (𝓕 (normalized (scaler 4 hM) (outputProjection ε M q u v) (hf.toLp f)) :
    Space Four) ξ = (𝓕 (hg.toLp _) : Space Four) ξ
  rw [h,h₁,h₂,multiplier_fourier _ _ hc hi]

end Flandrin.OpposingCutoff.Small
