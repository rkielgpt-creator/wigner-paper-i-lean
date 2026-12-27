module
public import PlaneChart
public import WignerSymbol

@[expose] public section

/-!
# The angular ridge identity on the physical plane

For original Schwartz waves, both integrals converge absolutely. Rotation is defined
on L² and the statement needs no regularity premise about its representative.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

private theorem ridge_chart (h t : ℝ) (f g : 𝓢(ℝ, ℂ)) (b : ℝ → ℂ) :
    (fun z : ℂ => b (lineProjection t z) * wigner h f g z.re z.im) ∘ planeChart t =
    fun qp : ℝ × ℝ => b qp.1 * wignerLp h (f.toLp 2) (g.toLp 2) (ray t qp.1 qp.2) := by
  ext qp : 1
  simp only [Function.comp_apply, planeChart_apply, lineProjection_ray, wignerLp_schwartz]

theorem physical_ridge_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ))
    {b : ℝ → ℂ} (hs : RidgeSymbol b) :
    Integrable (fun z : ℂ => b (lineProjection t z) * wigner h f g z.re z.im) := by
  rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
    ridge_chart]
  exact ray_symbol_integrable hh t f g hs

private theorem weighted_marginal {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ)) (b : ℝ → ℂ) :
    (fun q : ℝ => ∫ p, b q * wignerLp h (f.toLp 2) (g.toLp 2) (ray t q p)) =ᵐ[volume]
    fun q => b q * (rotatedWave hh t f q * conj (rotatedWave hh t g q)) := by
  filter_upwards [rotated_marginal hh t f g] with q hq
  rw [integral_const_mul,hq]

theorem rotated_ridge_integrable {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ))
    {b : ℝ → ℂ} (hs : RidgeSymbol b) :
    Integrable (fun q => b q * (rotatedWave hh t f q * conj (rotatedWave hh t g q))) :=
  (ray_symbol_integrable hh t f g hs).integral_prod_left.congr (weighted_marginal hh t f g b)

theorem physical_angular_ridge {h : ℝ} (hh : 0 < h) (t : ℝ) (f g : 𝓢(ℝ, ℂ))
    {b : ℝ → ℂ} (hs : RidgeSymbol b) :
    (∫ z : ℂ, b (lineProjection t z) * wigner h f g z.re z.im) =
      ∫ q, b q * (rotatedWave hh t f q * conj (rotatedWave hh t g q)) := by
  rw [← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod, integral_prod]
  · apply integral_congr_ae
    simpa only [planeChart_apply, lineProjection_ray, wignerLp_schwartz]
      using weighted_marginal hh t f g b
  · simpa only [Measure.volume_eq_prod, planeChart_apply, lineProjection_ray, wignerLp_schwartz]
      using ray_symbol_integrable hh t f g hs

theorem physical_angular_ridge_sq {h : ℝ} (hh : 0 < h) (t : ℝ) (f : 𝓢(ℝ, ℂ))
    {b : ℝ → ℂ} (hs : RidgeSymbol b) :
    (∫ z : ℂ, b (lineProjection t z) * wigner h f f z.re z.im) =
      ∫ q, b q * (‖rotatedWave hh t f q‖:ℂ)^2 := by
  simp_rw [physical_angular_ridge hh t f f hs, Complex.mul_conj']

#print axioms physical_ridge_integrable
#print axioms rotated_ridge_integrable
#print axioms physical_angular_ridge
#print axioms physical_angular_ridge_sq
end Wigner.Fock
