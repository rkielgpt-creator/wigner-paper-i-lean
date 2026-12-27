module
public import AngularRidge

@[expose] public section

/-! Total mass and directional first moments on original Schwartz waves. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

theorem schwartz_inner (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (g.toLp 2 (volume : Measure ℝ)) (f.toLp 2) =
      ∫ x, f x * conj (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p:=2) (by norm_num), g.coeFn_toLp (p:=2) (by norm_num)]
    with x hf hg
  rw [hf,hg,RCLike.inner_apply]

theorem position_pairing (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ ((timesPosition g).toLp 2 (volume : Measure ℝ)) (f.toLp 2) =
      inner ℂ (g.toLp 2) ((timesPosition f).toLp 2) := by
  rw [schwartz_inner, schwartz_inner]
  apply integral_congr_ae
  filter_upwards with x
  rw [timesPosition_apply, timesPosition_apply, map_mul, Complex.conj_ofReal]
  ring

theorem derivative_pairing (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ ((waveDerivative g).toLp 2 (volume : Measure ℝ)) (f.toLp 2) =
      -inner ℂ (g.toLp 2) ((waveDerivative f).toLp 2) := by
  rw [schwartz_inner, schwartz_inner, waveDerivative_eq, waveDerivative_eq]
  exact SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g
    (((ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap).flip)

private theorem constantRidge : RidgeSymbol (fun _ => (1:ℂ)) :=
  ridgeSymbol_of_bounded measurable_const (M := 1) (by simp)

theorem wigner_plane_integrable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℂ => wigner h f g z.re z.im) := by
  simpa only [one_mul] using physical_ridge_integrable hh 0 f g constantRidge

theorem wigner_total {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) :
    (∫ z : ℂ, wigner h f g z.re z.im) = inner ℂ (g.toLp 2 (volume : Measure ℝ)) (f.toLp 2) := by
  have ht := physical_angular_ridge hh 0 f g constantRidge
  simp only [one_mul] at ht
  rw [ht, ← (oscillatorRotation hh 0).inner_map_map, L2.inner_def]
  simp only [RCLike.inner_apply,rotatedWave]

def quadratureDifferential (h t : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (cos t : ℂ) • timesPosition f + (-Complex.I * h * (sin t : ℂ)) • waveDerivative f

theorem quadratureDifferential_apply (h t : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadratureDifferential h t f x = ((x*cos t:ℝ):ℂ)*f x -
      Complex.I * h * (sin t : ℂ) * deriv (⇑f) x := by
  simp only [quadratureDifferential,add_apply,smul_apply,smul_eq_mul,timesPosition_apply,
    waveDerivative_eq,Complex.ofReal_mul]
  ring

private theorem directional_weight {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) (z : ℂ) :
    (lineProjection t z : ℂ) * wigner h f g z.re z.im =
      ((cos t:ℂ)/2) * (wigner h (timesPosition f) g z.re z.im + wigner h f (timesPosition g) z.re z.im) +
      (-Complex.I * h * (sin t : ℂ)/2) *
        (wigner h (waveDerivative f) g z.re z.im - wigner h f (waveDerivative g) z.re z.im) := by
  rw [wigner_position hh, wigner_momentum hh, lineProjection]
  push_cast
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hc : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem wigner_directional_moment {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    (∫ z : ℂ, (lineProjection t z : ℂ) * wigner h f g z.re z.im) =
    inner ℂ (g.toLp 2 (volume : Measure ℝ)) ((quadratureDifferential h t f).toLp 2) := by
  simp_rw [directional_weight hh t f g]
  have ha := wigner_plane_integrable hh (timesPosition f) g
  have hb := wigner_plane_integrable hh f (timesPosition g)
  have hc := wigner_plane_integrable hh (waveDerivative f) g
  have hd := wigner_plane_integrable hh f (waveDerivative g)
  rw [integral_add,
    integral_const_mul, integral_const_mul, integral_add ha hb, integral_sub hc hd]
  case hf => exact (ha.add hb).const_mul _
  case hg => exact (hc.sub hd).const_mul _
  simp only [wigner_total hh, position_pairing, derivative_pairing]
  change _ = inner ℂ _ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (quadratureDifferential h t f))
  rw [quadratureDifferential, map_add, map_smul, map_smul, inner_add_right,
    inner_smul_right, inner_smul_right]
  simp only [SchwartzMap.toLpCLM_apply]
  ring

#print axioms derivative_pairing
#print axioms wigner_plane_integrable
#print axioms wigner_total
#print axioms quadratureDifferential_apply
#print axioms wigner_directional_moment
end Wigner.Fock
