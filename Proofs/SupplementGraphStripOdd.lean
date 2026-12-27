module
public import SupplementGraphStripLine

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set FixedCount InverseCutoff
variable {ε : ℝ}

theorem odd_lines (hd : 0 < d) (h : ∀ flip : Bool, ScalarOddLine d ε flip) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ (flip : Bool) (X : Leg),
      LineEstimate d ε flip X (oddLeg w) := by
  obtain ⟨p,hp,hP⟩ := one_line hd (h false)
  obtain ⟨q,hq,hQ⟩ := one_line hd (h true)
  refine ⟨min p q,lt_min hp hq,?_⟩
  intro w hw hw' flip X
  cases flip
  · exact hP _ hw (le_min_iff.mp hw').1 X
  · exact hQ _ hw (le_min_iff.mp hw').2 X

theorem odd_bounds (hd : 0 < d) (h : ∀ flip : Bool, ScalarOddLine d ε flip)
    (hsq : ∀ A : ℝ, 0 < A →
      ∃ w : ℝ, 0 < w ∧ w ≤ A ∧ finiteControl d ε (oddLeg w) (oddLeg w)) :
    ∀ A : ℝ, 0 < A → ∃ w q : ℝ, 0 < w ∧ 0 < q ∧ q ≤ w/2 ∧ w ≤ A ∧ OddBounds d ε w q := by
  intro A hA
  obtain ⟨r,hr,hl⟩ := odd_lines hd h
  obtain ⟨w,hw,hw',hb⟩ := hsq (min A r) (lt_min hA hr)
  obtain ⟨hW,hR⟩ := le_min_iff.mp hw'
  exact ⟨w,w/2,hw,by positivity,le_rfl,hW,hb,
    fun flip => hl _ hw hR flip _,fun flip => hl _ (by positivity) (by linarith) flip _⟩

#print axioms odd_bounds
end Flandrin.Graph
