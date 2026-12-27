module
public import FixedGaussianBoolean
public import FixedSchwartzWigner

@[expose] public section

/-! The normal-coordinate Boolean estimate on the full Schwartz space.
The single analytic input is the family of scalar multiplier estimates. -/
noncomputable section
namespace Flandrin.FixedCount.FlatData
open MeasureTheory Set
open scoped SchwartzMap

variable {ι : Type*} [Fintype ι] {d n : ℕ} (D : FlatData ι n)
    (a : Fin d → ι → ℝ) (θ : ι → ℝ)

theorem normalPattern_measurable (φ : (ι → Bool) → Prop) :
    MeasurableSet (D.normalPattern a θ φ) := by
  let v (i : ι) (x : PhaseX (d+n)) := θ i + D.normalPolynomial a i x
  have hv (i : ι) : Measurable (v i) := measurable_const.add (D.normalPolynomial_measurable a i)
  have hφ : MeasurableSet {p | φ p} := (Set.to_countable _).measurableSet
  exact Dirichlet.measurable_signs hv hφ

theorem schwartz_boolean_bound
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (φ : (ι → Bool) → Prop)
    (f g : 𝓢(Vec (d+n),ℂ)) :
    ‖∫ x in D.normalPattern a θ φ, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x
      ∂phaseVolume (d+n)‖ ≤
      4^Fintype.card ι * B * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  apply schwartz_cut_bound _ (D.normalPattern_measurable a θ φ)
  intro S T c e z w
  exact D.gaussian_boolean_bound a θ hB h ha φ c e z w

theorem schwartz_boolean_wignerN
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ S : Finset ι, ScalarEstimate (↥S) (Fin d) B)
    (ha : ∀ j i, 0 ≤ a j i) (φ : (ι → Bool) → Prop)
    (f g : 𝓢(Vec (d+n),ℂ)) :
    ‖∫ x in D.normalPattern a θ φ, wignerN f g (qCoord x) (pCoord x) ∂phaseVolume (d+n)‖ ≤
      4^Fintype.card ι * B * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  simp_rw [← schwartz_wignerPhase]
  exact D.schwartz_boolean_bound a θ hB h ha φ f g

#print axioms normalPattern_measurable
#print axioms schwartz_boolean_bound
#print axioms schwartz_boolean_wignerN
end Flandrin.FixedCount.FlatData

