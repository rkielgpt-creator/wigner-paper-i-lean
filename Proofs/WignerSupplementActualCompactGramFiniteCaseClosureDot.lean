module
public import WignerSupplementActualCompactGramAnalyticFamilyDot
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! Finite-case closure for the single actual analytic Gram
family on the common coefficient box. Actual sample locations
can vary with finitely many physical slot patterns; each case
has a common true positive sample. The closure is still in the
same coefficient-array space, not a disjoint collection of limit
groups. Each closure parameter retains a positive value at some
actual sample, without asserting a single sample for all cases. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set
open scoped Topology

variable {Θ V P C : Type*} [TopologicalSpace Θ] [T2Space Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite C]

/-- One fixed analytic family and one fixed compact coefficient
box. The actual positive sample may vary with the finite case,
but it is literally constant throughout that case. The closure
of the actual coefficients therefore has a positive analytic
witness at every parameter. Empty cases impose no condition. -/
theorem paperCoefficientGram_finiteCase_closure_dot
    (f : Θ→V→ℝ) (B : Set Θ) (U : Set V) (hB : IsCompact B)
    (hF : PaperJointDirectionalAnalyticDot f B U)
    (a : P→Θ) (caseOf : P→C) (sample : P→V)
    (ha : ∀ p,a p∈B) (hs : ∀ p,sample p∈U)
    (hSame : ∀ p q,caseOf p=caseOf q→sample p=sample q)
    (η : ℝ) (_hη : 0<η) (hRank : ∀ p,η≤f (a p) (sample p)) :
    let K := closure (Set.range a)
    IsCompact K ∧ K⊆B ∧ PaperJointDirectionalAnalyticDot f K U ∧
      ∀ θ∈K,∃ x∈U,η≤f θ x := by
  classical
  dsimp only
  have hRange : Set.range a⊆B := by
    rintro θ ⟨p,rfl⟩
    exact ha p
  have hK : closure (Set.range a)⊆B := closure_minimal hRange hB.isClosed
  have hCompact : IsCompact (closure (Set.range a)) := hB.of_isClosed_subset isClosed_closure hK
  let A : C→Set Θ := fun c=>a '' {p | caseOf p=c}
  have hClosed : IsClosed (⋃ c,closure (A c)) :=
    isClosed_iUnion_of_finite (fun _=>isClosed_closure)
  have hRangeUnion : Set.range a⊆⋃ c,closure (A c) := by
    rintro θ ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨caseOf p,subset_closure ⟨p,rfl,rfl⟩⟩
  have hCover : closure (Set.range a)⊆⋃ c,closure (A c) :=
    closure_minimal hRangeUnion hClosed
  refine ⟨hCompact,hK,paperJointDirectionalAnalytic_monoParameter_dot hF hK,?_⟩
  intro θ hθ
  obtain ⟨c,hc⟩ := mem_iUnion.mp (hCover hθ)
  have hNonempty : (A c).Nonempty := by
    by_contra hn
    have he : A c=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hc
  obtain ⟨_,⟨p₀,hp₀,rfl⟩⟩ := hNonempty
  have hAB : A c⊆B := by
    rintro ξ ⟨p,_,rfl⟩
    exact ha p
  have hRankCase : ∀ ξ∈A c,η≤f ξ (sample p₀) := by
    rintro ξ ⟨p,hp,rfl⟩
    have hp' : caseOf p=c := hp
    have hp₀' : caseOf p₀=c := hp₀
    rw [←hSame p p₀ (hp'.trans hp₀'.symm)]
    exact hRank p
  obtain ⟨_,_,hLower⟩ := paperCoefficientGram_closure_positive_dot
    f B U (A c) hB hAB hF (sample p₀) (hs p₀) η hRankCase
  exact ⟨sample p₀,hs p₀,hLower θ hc⟩

/-- The exact nonzero hypothesis of the compact-fiber
finite-type theorem follows from actual positive sampled rank
in finitely many physical cases. -/
theorem paperCoefficientGram_finiteCase_nonzero_dot
    (f : Θ→V→ℝ) (B : Set Θ) (U : Set V) (hB : IsCompact B)
    (hF : PaperJointDirectionalAnalyticDot f B U)
    (a : P→Θ) (caseOf : P→C) (sample : P→V)
    (ha : ∀ p,a p∈B) (hs : ∀ p,sample p∈U)
    (hSame : ∀ p q,caseOf p=caseOf q→sample p=sample q)
    (η : ℝ) (hη : 0<η) (hRank : ∀ p,η≤f (a p) (sample p)) :
    let K := closure (Set.range a)
    IsCompact K ∧ K⊆B ∧ PaperJointDirectionalAnalyticDot f K U ∧
      ∀ θ∈K,∃ x∈U,f θ x≠0 := by
  obtain ⟨hK,hKB,hA,hPos⟩ := paperCoefficientGram_finiteCase_closure_dot
    f B U hB hF a caseOf sample ha hs hSame η hη hRank
  refine ⟨hK,hKB,hA,?_⟩
  intro θ hθ
  obtain ⟨x,hx,hxPos⟩ := hPos θ hθ
  exact ⟨x,hx,ne_of_gt (hη.trans_le hxPos)⟩

#print axioms paperCoefficientGram_finiteCase_closure_dot
#print axioms paperCoefficientGram_finiteCase_nonzero_dot

end Wigner.SupplementPV.AnalyticWordControlDot
