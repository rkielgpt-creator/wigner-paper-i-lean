module
public import UnboundedNormalForm
public import UnboundedComplement
public import UnboundedRotation

@[expose] public section

/-!
# Reduction of the unbounded classification to the two graph results

The hypotheses below are the finite-index implication of Theorem 3.2
and the exclusion in the finite endpoint lemma, both at the level
of the complementary Schwartz form.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Wigner.Fock Filter

def WholeLineRigidity : Prop :=
  ∀ (f : ℝ → ℝ) (k : ℕ), Continuous f → IndexLE (subgraphForm f) k →
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, f x = a*x^2 + b*x + c

def ProperIntervalExclusion : Prop :=
  ∀ (D : Set ℝ) (f : ℝ → ℝ), IsOpen D → D.Nonempty → Convex ℝ D → D ≠ univ →
    ConvexOn ℝ D f → ContinuousOn f D → ∀ k : ℕ,
      ¬ IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k

variable {K : Set ℂ}

theorem complementRegionForm_rotation {θ : ℝ} {S : Set ℂ}
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) (k : ℕ) :
    IndexLE (complementRegionForm K) k ↔ IndexLE (complementRegionForm S) k :=
  rotation_complement_index_iff he k (fun _ => rfl) (fun _ => rfl)

theorem finite_index_unboundedNormalForm
    (hproper : ProperIntervalExclusion) (hfull : WholeLineRigidity)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {k : ℕ} (hk : IndexLE (complementRegionForm K) k) :
    unboundedNormalForm K := by
  obtain ⟨θ,D,ho,hn,hd,h⟩ := unbounded_convex_geometry hc hi hu
  rcases h with h|⟨f,hf,hcont,he⟩
  · exact ⟨θ,Or.inl ⟨D,ho,hn,hd,h⟩⟩
  have hindex := (complementRegionForm_rotation he k).mp hk
  have hD : D = univ := by
    by_contra hu'
    exact hproper D f ho hn hd hu' hf hcont k hindex
  subst D
  simp only [mem_univ,true_and,complementRegionForm_epigraph] at hindex
  obtain ⟨a,b,c,ha,hq⟩ := hfull f k (continuousOn_univ.mp hcont) hindex
  simp only [mem_univ,true_and,hq] at he
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simp only [zero_mul,zero_add] at he
    exact affine_unboundedNormalForm b c he
  · exact ⟨θ,Or.inr ⟨a,b,c,ha,he⟩⟩

#print axioms complementRegionForm_rotation
#print axioms finite_index_unboundedNormalForm
end Wigner.NegativeCorrection
