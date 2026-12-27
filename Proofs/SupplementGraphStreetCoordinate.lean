module
public import SupplementGraphStreetMass

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}


/-- Lift the curve to the product with the translation coordinates. -/
def streetShift {G E P : Type*} [Mul G] [Add E] [MeasurableSpace P]
    (τ : Measure P) (g : P → G) (ξ : P → E) (K : P → ℂ) (F : G × E → ℂ) (z : G × E) :=
  ∫ t, K t * F (z.1 * g t, z.2 + ξ t) ∂τ

variable {G E P : Type*} [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace P]
  [Mul G] [Add E] {μ : Measure G} {ν : Measure E} {τ : Measure P}
  {S T : Set G} {B D : Set E} {g : P → G} {ξ : P → E} {K : P → ℂ} {L : ℝ}


/-- Local, scalar and unmodulated. Both window measures are products. -/
def StreetEstimate (μ : Measure G) (ν : Measure E) (S T : Set G) (B D : Set E)
    (τ : Measure P) (g : P → G) (ξ : P → E) (K : P → ℂ) (L : ℝ) : Prop :=
  ∀ F : G × E → ℂ, Measurable F → Function.support F ⊆ T ×ˢ D →
    localL2MassDot ((μ.restrict T).prod (ν.restrict D)) F ≠ ∞ →
    localL2MassDot ((μ.restrict S).prod (ν.restrict B)) (streetShift τ g ξ K F) ≤
      ENNReal.ofReal (L^2) * localL2MassDot ((μ.restrict T).prod (ν.restrict D)) F

def coordinateCost (L : ℝ) (V W : ℝ≥0∞) := Real.sqrt (L^2 * W.toReal / V.toReal)

theorem coordinate_cost {V W : ℝ≥0∞} (hV : V ≠ 0) (hv : V ≠ ∞) (hw : W ≠ ∞) (L : ℝ) :
    ENNReal.ofReal ((coordinateCost L V W)^2) * V = ENNReal.ofReal (L^2) * W := by
  rw [coordinateCost,Real.sq_sqrt (by positivity),
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hV hv),ENNReal.ofReal_toReal hv,
    ENNReal.div_mul_cancel hV hv, ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal hw]

omit [MeasurableSpace G] [MeasurableSpace E] in
theorem street_shift_character (χ : E → ℂ) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (f : G → ℂ) (ht : ∀ u ∈ B, ∀ t, K t ≠ 0 → u + ξ t ∈ D)
    (z : G × E) (hz : z.2 ∈ B) :
    streetShift τ g ξ K (fun p => D.indicator χ p.2 * f p.1) z =
      χ z.2 * localScalarTranslationDot τ g (fun t => K t * χ (ξ t)) f z.1 := by
  rw [streetShift,localScalarTranslationDot,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hk : K t = 0
  · simp [hk]
  rw [indicator_of_mem (ht _ hz t hk),hm]
  ring

#print axioms coordinate_cost
end Flandrin.Graph
