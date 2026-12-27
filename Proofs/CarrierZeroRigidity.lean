module
public import CarrierIndexZero
public import CarrierPhysical
public import CarrierDiagonal
public import CarrierPolynomialBranch

@[expose] public section

/-!
# Rigidity of continuous graphs of index zero

Paper I, Theorem 3.2, forward direction at index zero. The only
regularity hypothesis on the real height is continuity. The growth
condition is needed only for the quadratic conclusion.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real

variable {f : ℝ → ℝ}

/-- Index zero for the complementary subgraph form on Schwartz waves
forces the height to extend to an entire function. -/
theorem zero_index_entire (hf : Continuous f) (hk : IndexLE (subgraphForm f) 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  apply entire_of_zero_index_packets hf hk (A := 4) (c := 1/32)
    (by norm_num) (by norm_num) (fun hσ => pairingG_packets hf hσ)
  filter_upwards [pairingG_diagonal_decay hf] with a ha
  filter_upwards [ha] with M hM
  intro x l hx hl
  obtain ⟨h₁,h₂⟩ := hM x l hx hl
  exact ⟨h₁, h₂.trans (by norm_num)⟩

/-- Even without any growth hypothesis the continuous height is convex. -/
theorem zero_index_convex (hf : Continuous f) (hk : IndexLE (subgraphForm f) 0) :
    ConvexOn ℝ Set.univ f := by
  obtain ⟨F,hF,hr⟩ := zero_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk ⊢
  exact finite_index_convex hF him hk

/-- An upper bound of polynomial growth gives the quadratic conclusion,
including the affine and constant cases. -/
theorem zero_index_quadratic_of_growth (hf : Continuous f)
    (hk : IndexLE (subgraphForm f) 0) {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x : ℝ, f x ≤ C * (1 + |x|) ^ n) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, f x = a*x^2 + b*x + c := by
  obtain ⟨F,hF,hr⟩ := zero_index_entire hf hk
  have him (t : ℝ) : (F t).im = 0 := by rw [hr]; rfl
  have he : (fun t : ℝ => (F t).re) = f := funext fun t => by rw [hr]; rfl
  rw [← he] at hk hg ⊢
  exact finite_index_quadratic_of_growth hF him hk hC hg

#print axioms zero_index_entire
#print axioms zero_index_convex
#print axioms zero_index_quadratic_of_growth
end Wigner.NegativeCorrection
