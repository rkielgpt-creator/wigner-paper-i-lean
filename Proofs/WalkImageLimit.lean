module
public import WalkHausdorff
public import WalkMoments
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-!
# Convergence of uniform laws under moving coordinate maps
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 157-161 at da01ca20.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Metric
variable {K : Set ℂ} {S : ℕ → Set ℂ}
    (hk : IsCompact K) (hc : ∀ n, IsCompact (S n))
    (hi : (interior K).Nonempty) (hj : ∀ n, (interior (S n)).Nonempty)
    (hv : Convex ℝ K) (hw : ∀ n, Convex ℝ (S n))
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))

theorem tendsto_apply_plane {A : ℕ → (ℂ ≃ₗ[ℝ] ℂ)} {B : ℂ ≃ₗ[ℝ] ℂ}
    (ha : ∀ v : ℂ, Tendsto (fun n => A n v) atTop (𝓝 (B v)))
    {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => A n (z n)) atTop (𝓝 (B w)) := by
  have he (L : ℂ ≃ₗ[ℝ] ℂ) (y : ℂ) :
      L y = y.re • L 1 + y.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul]
  simp_rw [he (A _) (z _), he B w]
  exact ((Complex.continuous_re.continuousAt.tendsto.comp hz).smul (ha 1)).add
    ((Complex.continuous_im.continuousAt.tendsto.comp hz).smul (ha Complex.I))

include hk hc hi hj hv hw hd

theorem tendsto_body_image {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hcF : ∀ n, Continuous (F n)) (hcf : Continuous f)
    (hl : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z))) (g : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => ∫ z, g z ∂(bodyLaw (S n)).map (F n)) atTop
      (𝓝 (∫ z, g z ∂(bodyLaw K).map f)) := by
  have he := hi.mono interior_subset
  have hn := fun n => (hj n).mono interior_subset
  have ha := tendsto_area hk hc he hn hv hw hd
  have hp := volume.measure_pos_of_nonempty_interior hi
  have ht := tendsto_moving_integral hk hc he hn hv hw hd (fun z => g (f z))
    (fun n z => g (F n z)) (fun n => g.continuous.comp (hcF n))
    (fun z => g.continuous.continuousAt.tendsto.comp (hl z))
    (fun _ => ‖g‖) continuous_const (fun n z => g.norm_coe_le_norm (F n z))
  simp_rw [integral_map (hcF _).measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hcf.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  simp only [bodyLaw, integral_smul_measure, ENNReal.toReal_inv]
  exact (ha.inv₀ (ENNReal.toReal_pos hp.ne' hk.measure_ne_top).ne').smul ht

#print axioms tendsto_apply_plane
#print axioms tendsto_body_image
end Wigner.Walk
