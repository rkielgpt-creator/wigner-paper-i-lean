module
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
/-- Density of an arbitrary finite product law with separately integrable
nonnegative factors. Proved by rectangles and finite-dimensional Fubini. -/
theorem pi_density {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (w : ι → ℝ → ℝ) (hi : ∀ i, Integrable (w i) (μ i)) (hn : ∀ i t, 0 ≤ w i t)
    [∀ i, SigmaFinite ((μ i).withDensity (fun t => ENNReal.ofReal (w i t)))] :
    Measure.pi (fun i => (μ i).withDensity (fun t => ENNReal.ofReal (w i t))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, w i (x i))) := by
  classical
  apply Measure.pi_eq
  intro S hS
  let W (x : ι → ℝ) := ∏ i, w i (x i)
  have hwi : Integrable W (Measure.pi μ) := Integrable.fintype_prod hi
  have hwn (x : ι → ℝ) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hn _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  change (∫⁻ x in univ.pi S, ENNReal.ofReal (W x) ∂Measure.pi μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hwi.integrableOn (Eventually.of_forall hwn), Measure.restrict_pi_pi]
  unfold W
  rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [withDensity_apply _ (hS i)]
    exact ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (Eventually.of_forall (hn i))
  · intro i _
    exact integral_nonneg (hn i)
#print axioms pi_density
end
end Flandrin
