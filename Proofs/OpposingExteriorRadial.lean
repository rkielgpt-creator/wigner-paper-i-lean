module
public import OpposingExteriorKernel
public import OpposingExteriorGaussian

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Exterior
open MeasureTheory Set Filter
open scoped ComplexConjugate SchwartzMap ContDiff

/-- Uniform fixed-harmonic weak bound from the fully weighted
oscillatory kernel. The energy multiplier may have unbounded support. -/
theorem radial_bound {e L R q η l u C δ : ℝ}
    (he : 0 < e) (hR : 0 < R) (hq : 0 < q) (hl : 0 < l)
    (hη : 0 < η) (hs : 2*η ≤ q*l/4)
    (j ℓ : ℕ) {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz)
    (hχs : HasCompactSupport χ) {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hK : ∀ g : ℝ, 1/2 ≤ |g| → |g| ≤ 2 → ∀ U V : ℝ, 0 < U → 0 < V →
      ‖kernel e L R q η l u j ℓ χ χz E g U V‖ ≤ C * Real.exp (-δ*(U+V)))
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    ‖radialBand e L R q η l u j ℓ χ χz E v f‖ ≤
      4*Real.pi*(C/(2*δ)) * (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖) := by
  obtain ⟨W,hW⟩ := radial_box (L:=L) (η:=η) (u:=u) he hR hq hl j ℓ hχ hz hχs hE v f hv hf
  have hp : 0 < R*q^2 := by positivity
  let V := retainedRescaledTest hp v hv
  let F := retainedRescaledTest hp f hf
  let K := kernel e L R q η l u j ℓ χ χz E
  let J := fun g => ∫ p, K g p.1 p.2 * (conj (V p.1)*F p.2) ∂retainedUVMeasure W
  have hJ (g : ℝ) (_ : g ∈ Ioc (-2:ℝ) 2) :
      ‖J g‖ ≤ C/(2*δ) * (‖V.toLp 2 volume‖*‖F.toLp 2 volume‖) := by
    apply gaussian_pair hδ hC W V F
    intro U Y hU hY
    by_cases hg : retainedShell g = 0
    · unfold K
      rw [kernel_zero hg,norm_zero]
      positivity
    · obtain ⟨h₁,h₂⟩ := retained_shell_support g hg
      exact hK g h₁ h₂ U Y hU hY
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Ioc_lt_top hJ
  rw [Real.volume_real_Ioc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hb
  rw [hW,original_kernel (v:=fun x => conj (retainedRescale (R*q^2) v x))
    (f:=retainedRescale (R*q^2) f) he hR hq hl hη hs j ℓ hχ hz hE (Complex.continuous_conj.comp V.continuous)
    F.continuous,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  refine (mul_le_mul_of_nonneg_left hb Real.pi_pos.le).trans_eq ?_
  unfold V F
  rw [retained_rescale_norm,retained_rescale_norm]
  ring

end Wigner.Opposing.Tube.Exterior
