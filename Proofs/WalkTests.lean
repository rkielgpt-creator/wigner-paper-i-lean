module
public import WalkFinite
public import WalkMargin

@[expose] public section

/-!
# The finite planar walk criterion on the normalized body

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 38-50 and 149-157 at bbef314e. Quantifying over real
spectral values avoids assigning a real supremum to an unbounded union.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Wigner.Strip.Interior

variable {K : Set ℂ}

theorem normalized_walk_tests (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) :
    (∀ n : ℕ, 0 < n → 0 < geometricTest (walkLaw K) n) ∧
    (∀ b : ℝ, (∀ R : ℝ, 0 < R → ∀ s ∈ spectrum ℝ (localization one_pos (scaled_compact hk R)),
        s ≤ b) ↔ ∀ n : ℕ, 0 < n → geometricTest (walkLaw K) n ≤ taylor (2*n^2+1) (n*b)) ∧
    (∀ b : ℝ, (∃ R : ℝ, 0 < R ∧ ∃ s ∈ spectrum ℝ (localization one_pos (scaled_compact hk R)),
        b < s) → ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < geometricTest (walkLaw K) n) ∧
    (BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (geometricTest (walkLaw K) n) / n) atTop
        (𝓝 (sSup (dilateSpectra hk)))) ∧
    (¬ BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (geometricTest (walkLaw K) n) / n) atTop atTop) := by
  refine ⟨fun _ hn => walkTest_pos hk hK hn, ?_, ?_,
    walkTest_limit hk hK hne, walkTest_unbounded hk hK hne⟩
  · intro b
    rw [← walkTest_iff hk hK hne]
    constructor
    · rintro h s ⟨R,hR,hs⟩
      exact h R hR s hs
    · exact fun h R hR s hs => h s ⟨R,hR,hs⟩
  · rintro b ⟨R,hR,s,hs,hb⟩
    exact walkTest_failure hk hK hne ⟨s,⟨R,hR,hs⟩,hb⟩

theorem normalized_walk_one (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) :
    (∀ s ∈ dilateSpectra hk, s ≤ 1) ↔
      ∀ n : ℕ, 0 < n → geometricTest (walkLaw K) n ≤ taylor (2*n^2+1) n := by
  simpa only [mul_one] using walkTest_iff hk hK hne 1

#print axioms normalized_walk_tests
#print axioms normalized_walk_one
end Wigner.Walk
