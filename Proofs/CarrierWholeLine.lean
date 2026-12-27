module
public import CarrierRapidContradictionDot
public import CarrierFiniteIndex
public import CarrierQuadraticConverse
public import UnboundedForward

@[expose] public section

/-! Paper I, Theorem 3.2. The height is only assumed continuous. -/
noncomputable section
namespace Wigner.NegativeCorrection

theorem whole_line_rigidity : WholeLineRigidity := by
  intro f k hf hk
  obtain ⟨F,hF,hr⟩ := finite_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk ⊢
  exact finite_index_quadratic_entire_dot hF him hk

theorem graph_index_iff {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    IndexLE (subgraphForm f) k ↔ ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, f x = a*x^2 + b*x + c := by
  refine ⟨whole_line_rigidity f k hf, ?_⟩
  rintro ⟨a,b,c,ha,h⟩
  rw [funext h]
  exact quadratic_index_le k ha b c

theorem graph_index_dichotomy {f : ℝ → ℝ} (hf : Continuous f) :
    IndexLE (subgraphForm f) 0 ∨ ∀ k : ℕ, ¬ IndexLE (subgraphForm f) k := by
  by_cases h : IndexLE (subgraphForm f) 0
  · exact Or.inl h
  · exact Or.inr fun k hk => h ((graph_index_iff hf 0).mpr ((graph_index_iff hf k).mp hk))

#print axioms whole_line_rigidity
#print axioms graph_index_iff
#print axioms graph_index_dichotomy
end Wigner.NegativeCorrection
