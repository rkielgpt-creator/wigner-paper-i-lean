module
public import OpposingSmallNormalize

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

/-- A pointwise identity for the symbol gives the normalized multiplier
on every L² input. -/
theorem shell_of_symbol (hR : 0 < R) (ε : ℝ) (w : Cutoff d)
    (m : Cart d → ℂ) (hm : ∀ ξ, ‖m ξ‖ ≤ 1) (hz : ∀ ξ, ‖ξ‖ < r → m ξ = 0)
    (he : ∀ ξ : Cart d, (w.fn (√(paperB ε) • scaleFrequency d hR ξ.ofLp):ℂ) =
      m (L⁻¹ • ξ)) :
    Shell L r (normalized (scaler d hR) (transform d ε w.position)) := by
  refine ⟨m,hm,hz,?_⟩
  intro f
  let U := scaler d hR
  let g := U.symm f
  let A := scaleFrequency d hR
  let T := transform d ε w.position
  have hgf : scaler d hR g = f := U.apply_symm_apply f
  have h₀ := scaler_fourier_ae hR g
  rw [hgf] at h₀
  have h₁ := scaler_fourier_ae hR (T g)
  have h₂ := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
    ((spatial_nonsingular A).ae (w.transformed_position ε g))
  filter_upwards [h₀,h₁,h₂] with ξ hξ hη h
  change forward d (T g) (A ξ.ofLp) =
    (w.fn (√(paperB ε) • A ξ.ofLp):ℂ) * forward d g (A ξ.ofLp) at h
  change (𝓕 (scaler d hR (T g)) : Space (Cart d)) ξ = m _ * (𝓕 f : Space (Cart d)) ξ
  unfold A at h
  rw [hη,hξ,h,he]
  ring

#print axioms shell_of_symbol
end Flandrin.OpposingCutoff.Small
