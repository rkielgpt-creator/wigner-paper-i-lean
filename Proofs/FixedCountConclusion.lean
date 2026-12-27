module
public import FixedUniformOperator
public import FixedCountEstimate
@[expose] public section

/-! The scalar estimate of Supplement Proposition 1.3 and the physical
operator of Theorem 2.9. The proofs have no analytic inputs. -/
noncomputable section
namespace Flandrin.FixedCount
open Difference MeasureTheory Real
open scoped ComplexInnerProductSpace

theorem uniform_normal_bound : ∃ K : ℝ, UniformNormalBound K := normal_estimate

theorem scalar_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (ρ : Type) [Fintype ρ],
      ScalarEstimate (Fin m) ρ (exp (C * m * log (2*(m:ℝ)))) := by
  obtain ⟨K,h⟩ := uniform_normal_bound
  refine ⟨max K 0 + 2,by positivity,?_⟩
  intro m hm ρ inst T a E ε U h₁ h₂ ht hb ha hE hε hU θ
  have he := uniform_scalar h (Fin m) ρ m hm (by simp) T a E ε U h₁ h₂ ht hb ha hE hε hU θ
  exact (he.trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=m)))).trans (boolean_cost hm _)

theorem commuting_boolean_sublevels :
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ)
    (A : Fin m → Quad d) (l : Fin m → Phase d) (c T : Fin m → ℝ),
    (∀ i, (A i).PosSemidef) → PoissonCommute A l → ∀ φ : (Fin m → Bool) → Prop,
    ∃! L : PhysicalH d →L[ℂ] PhysicalH d,
      ‖L‖ ≤ exp (C * m * log (2*(m:ℝ))) ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in booleanCut A l c T φ, wignerPhase F G x ∂phaseVolume d) = ⟪G,L F⟫ := by
  obtain ⟨K,h⟩ := uniform_normal_bound
  exact fixed_count_of_normal h

#print axioms scalar_estimate
#print axioms commuting_boolean_sublevels
end Flandrin.FixedCount
