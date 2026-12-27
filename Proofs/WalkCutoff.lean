module
public import HilbertSchmidtTransfer
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Detecting an eigenvector above a threshold

OUR-ADAPTATION by Ryan Kielhorn's Lean team of the bounded planar team's
`walk.tex` (d453a6b7, lines 107-112). The cutoff acts on the original
Hilbert space through Mathlib's continuous functional calculus.
-/

noncomputable section
namespace Wigner.Walk

/-- A continuous cutoff whose entire closed support lies above `r`. -/
theorem exists_edge_cutoff {r μ : ℝ} (h : r < μ) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioi r ∧
      (∀ s, 0 ≤ ψ s) ∧ (∀ s, ψ s ≤ 1) ∧ ψ μ = 1 := by
  have hs : {μ} ⊆ Set.Ioi r := Set.singleton_subset_iff.mpr h
  obtain ⟨ψ, hμ, hc, hsupp, hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton isOpen_Ioi hs
  exact ⟨ψ, ψ.continuous, hc, hsupp, fun s => (hb s).1, fun s => (hb s).2,
    hμ (Set.mem_singleton μ)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The square root of the cutoff fixes `u`, so it cannot annihilate a probe
with nonzero overlap. The cutoff's quadratic form is the squared norm of
the resulting vector. -/
theorem cfc_cutoff_pos {A : H →L[ℂ] H} {u g : H} {μ : ℝ} {ψ : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hu : A u = μ • u) (hg : inner ℂ g u ≠ 0)
    (hψ : Continuous ψ) (hn : ∀ s, 0 ≤ ψ s) (hμ : ψ μ = 1) :
    0 < (inner ℂ g (cfc ψ A g)).re := by
  let φ := fun s => Real.sqrt (ψ s)
  have hφ : Continuous φ := hψ.sqrt
  let B := cfc φ A
  have hB : IsSelfAdjoint B := cfc_predicate φ A
  have hBu : B u = u := by
    change cfc φ A u = u
    rw [Airy.cfc_on_eigenvector hA hu hφ]
    simp only [φ, hμ, Real.sqrt_one, one_smul]
  have hBg : B g ≠ 0 := by
    intro hz
    apply hg
    calc
      inner ℂ g u = inner ℂ g (B u) := by rw [hBu]
      _ = inner ℂ (B g) u := (hB.isSymmetric g u).symm
      _ = 0 := by rw [hz, inner_zero_left]
  have hsq : cfc ψ A = B * B := by
    refine Eq.trans (cfc_congr ?_) (cfc_mul φ φ A hφ.continuousOn hφ.continuousOn)
    intro s _
    exact (Real.mul_self_sqrt (hn s)).symm
  rw [hsq]
  change 0 < (inner ℂ g (B (B g))).re
  have hs : inner ℂ (B g) (B g) = inner ℂ g (B (B g)) := hB.isSymmetric _ _
  rw [← hs]
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hBg

#print axioms exists_edge_cutoff
#print axioms cfc_cutoff_pos

end Wigner.Walk
