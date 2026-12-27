module
public import FixedUniformScalar
@[expose] public section

/-! From normalized integrals to Theorem 2.9, with a single constant
chosen before the number of cuts, dimension, polynomials and thresholds. -/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Real
open scoped ComplexInnerProductSpace

def FixedCountTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ)
    (A : Fin m → Quad d) (l : Fin m → Phase d) (c T : Fin m → ℝ),
    (∀ i, (A i).PosSemidef) → PoissonCommute A l → ∀ φ : (Fin m → Bool) → Prop,
    ∃! L : PhysicalH d →L[ℂ] PhysicalH d,
      ‖L‖ ≤ exp (C * m * log (2*(m:ℝ))) ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in booleanCut A l c T φ, wignerPhase F G x ∂phaseVolume d) = ⟪G,L F⟫

theorem fixed_count_of_normal {K : ℝ} (h : UniformNormalBound K) : FixedCountTheorem := by
  refine ⟨max K 0 + 2,by positivity,?_⟩
  intro m hm d A l c T ha hb φ
  have hs (r : ℕ) (S : Finset (Fin m)) :
      ScalarEstimate (↥S) (Fin r) (fixedCost (max K 0) m) := by
    apply uniform_scalar h _ _ _ hm
    simpa using Fintype.card_le_of_injective (Subtype.val : ↥S → Fin m) Subtype.val_injective
  obtain ⟨L,⟨hL,hsa,hr⟩,_⟩ := commuting_cut_operator A l c T ha hb φ
    (show 0 ≤ fixedCost (max K 0) m from (Real.exp_pos _).le) hs
  rw [Fintype.card_fin] at hL
  exact ⟨L,⟨hL.trans (boolean_cost hm _),hsa,hr⟩,fun _ hM => schwartz_cut_unique hM.2.2 hr⟩

#print axioms fixed_count_of_normal
end Flandrin.FixedCount
