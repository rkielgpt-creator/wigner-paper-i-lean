module
public import AverageSymbol
public import IntegratedMehler

@[expose] public section

/-!
Extension of the plane identity to pairs with integrable cross Wigner
function. At fixed Hermite indices this integrability follows directly
from the two-parameter Mehler series with both parameters equal to 1/2.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {w : ℝ × ℝ → ℂ} {M h : ℝ}

theorem ridgeAverage_measurable (hw : Measurable w) : Measurable (ridgeAverage w) := by
  have hp : Continuous (fun p : ℂ × ℝ => (p.2, lineProjection p.2 p.1)) := by
    unfold lineProjection
    fun_prop
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right
    (f := fun z t => w (t, lineProjection t z))
    (hw.comp hp.measurable).stronglyMeasurable).measurable

private theorem ridge_plane_L1 {b : ℝ → ℂ} (hb : Measurable b) (hM : ∀ x, ‖b x‖ ≤ M)
    (hh : 0 < h) (t : ℝ) (f g : WaveSpace) (hi : Integrable (wignerLp h f g)) :
    inner ℂ g (ridgeOperator hb hM hh t f) =
      ∫ z : ℂ, b (lineProjection t z) * wignerLp h f g z := by
  have hP : Integrable (Function.uncurry
      (wigner h (oscillatorRotation hh t f) (oscillatorRotation hh t g)))
      (volume.prod volume) := by
    have ht := ((planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding).mpr hi
    simpa only [Function.comp_def, Function.uncurry, planeChart_apply, wignerLp_ray hh,
      Measure.volume_eq_prod] using! ht
  rw [ridgeOperator_inner, ← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod]
  simp only [planeChart_apply, lineProjection_ray, wignerLp_ray hh]
  have hmul := hP.bdd_mul (hb.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => hM p.1)
  rw [integral_prod]
  swap
  · exact hmul
  apply integral_congr_ae
  filter_upwards [wignerLp_marginal_ae hh _ _ hP] with q hq
  rw [integral_const_mul, hq]

/-- The plane formula for L² data under a single integrability hypothesis
on the actual Wigner transform. -/
theorem averageOp_plane_L1 (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M) (hh : 0 < h)
    (f g : WaveSpace) (hi : Integrable (wignerLp h f g)) :
    inner ℂ g (averageOp hw hM hh f) =
      ∫ z : ℂ, ridgeAverage w z * wignerLp h f g z := by
  let μ := volume.restrict (Ioo (-π) π)
  let F (t : ℝ) (z : ℂ) := w (t, lineProjection t z) * wignerLp h f g z
  have hp : Continuous (fun p : ℝ × ℂ => (p.1, lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hF : Integrable (Function.uncurry F) (μ.prod volume) :=
    (hi.comp_snd μ).bdd_mul (hw.comp hp.measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => hM (p.1, lineProjection p.1 p.2))
  rw [averageOp_inner]
  simp only [directionOp, ridge_plane_L1 _ _ hh _ f g hi]
  refine (congrArg (fun u => (2 * (π : ℂ))⁻¹ * u) (integral_integral_swap hF)).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold F ridgeAverage
  rw [integral_mul_const, mul_assoc]

/-- Gaussian domination at fixed indices, used solely for integrability. -/
theorem cross_integrable (hh : 0 < h) (n m : ℕ) :
    Integrable (fun z : ℂ => cross h z n m) := by
  let a := 1 / (3 * h)
  let d := (π * h) ^ 2 * (1 - (1/2 : ℝ) * (1/2))
  let p := (1/2 : ℝ) ^ n * (1/2) ^ m
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by
    unfold d
    exact mul_pos (by positivity) (by norm_num)
  have hp : 0 < p := by unfold p; positivity
  have hi : Integrable (fun z : ℂ => exp (-a * ‖z‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by
      have hg : (∫ z : ℂ, exp (-a * ‖z‖ ^ 2)) = π / a := by simpa using translated_gaussian ha 0
      rw [hg]
      positivity)
  refine (hi.const_mul (√((d * p)⁻¹))).mono' (cross_continuous h n m).aestronglyMeasurable ?_
  filter_upwards with z
  have hs := cross_mehler_series (X := 1/2) (Y := 1/2) (by norm_num) (by norm_num)
    (by norm_num) hh z
  have hle := le_hasSum hs (n, m) (fun _ _ => by positivity)
  have he : -(2 * ‖z‖ ^ 2 / h) * ((1 - 1/2) * (1 - 1/2) / (1 - 1/2 * (1/2))) =
      -a * ‖z‖ ^ 2 + -a * ‖z‖ ^ 2 := by unfold a; ring
  rw [he, Real.exp_add, ← sq] at hle
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div, ← div_div]
  exact (le_div_iff₀' hp).mpr hle

theorem averageOp_cross (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M) (hh : 0 < h)
    (n m : ℕ) :
    inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n)) =
      ∫ z : ℂ, ridgeAverage w z * cross h z n m := by
  have hi : Integrable (wignerLp h (hermiteLp hh n) (hermiteLp hh m)) := by
    rw [funext (wignerLp_basis hh n m)]
    exact cross_integrable hh n m
  rw [averageOp_plane_L1 hw hM hh _ _ hi, funext (wignerLp_basis hh n m)]

#print axioms ridgeAverage_measurable
#print axioms averageOp_plane_L1
#print axioms cross_integrable
#print axioms averageOp_cross

end Wigner.Strip.Interior
