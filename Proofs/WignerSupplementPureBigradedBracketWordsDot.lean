module
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Exact homogeneous bidegrees of pure Lie-bracket words.
The evaluation uses an arbitrary bilinear bracket; Jacobi and
finite dimensionality are not needed for this span lemma.
This is distinct from choosing a finite lower-span generating
subfamily or a normalized determinant frame. -/
namespace Wigner.SupplementPV.AnalyticWordControlDot

open Set
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

set_option genSizeOf false in
set_option genCtorIdx false in
inductive PureBigradedBracketWordDot where
  | first (n : ℕ)
  | second (n : ℕ)
  | bracket (l r : PureBigradedBracketWordDot)

noncomputable def pureWordDegreeDot : PureBigradedBracketWordDot → ℕ × ℕ :=
  PureBigradedBracketWordDot.rec (motive := fun _ => ℕ × ℕ)
    (fun n => (n+1,0)) (fun n => (0,n+1))
    (fun _ _ l r => (l.1+r.1,l.2+r.2))

noncomputable def pureWordEvalDot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E) :
    PureBigradedBracketWordDot → E :=
  PureBigradedBracketWordDot.rec (motive := fun _ => E)
    (fun n => X (n+1)) (fun n => Y (n+1))
    (fun _ _ l r => B l r)

/-- Span of evaluations of words with exactly the indicated
bidegree, not a larger lower-degree or total-degree space. -/
def pureBracketGradeDot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E)
    (d : ℕ × ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {v | ∃ w : PureBigradedBracketWordDot,
    pureWordDegreeDot w = d ∧ pureWordEvalDot B X Y w = v}

theorem pureBracketGrade_word_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E)
    (w : PureBigradedBracketWordDot) :
    pureWordEvalDot B X Y w ∈ pureBracketGradeDot B X Y (pureWordDegreeDot w) :=
  Submodule.subset_span ⟨w,rfl,rfl⟩

theorem pureBracketGrade_first_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E)
    (n : ℕ) (hn : 0 < n) : X n ∈ pureBracketGradeDot B X Y (n,0) := by
  cases n with
  | zero => omega
  | succ k => exact pureBracketGrade_word_dot B X Y (.first k)

theorem pureBracketGrade_second_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E)
    (n : ℕ) (hn : 0 < n) : Y n ∈ pureBracketGradeDot B X Y (0,n) := by
  cases n with
  | zero => omega
  | succ k => exact pureBracketGrade_word_dot B X Y (.second k)

theorem pureBracketGrade_bracket_dot (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (X Y : ℕ → E)
    (i j k l : ℕ) (v w : E)
    (hv : v ∈ pureBracketGradeDot B X Y (i,j))
    (hw : w ∈ pureBracketGradeDot B X Y (k,l)) :
    B v w ∈ pureBracketGradeDot B X Y (i+k,j+l) := by
  let T := pureBracketGradeDot B X Y (i+k,j+l)
  change v ∈ Submodule.span ℝ {v | ∃ w : PureBigradedBracketWordDot,
    pureWordDegreeDot w = (i,j) ∧ pureWordEvalDot B X Y w = v} at hv
  change w ∈ Submodule.span ℝ {v | ∃ w : PureBigradedBracketWordDot,
    pureWordDegreeDot w = (k,l) ∧ pureWordEvalDot B X Y w = v} at hw
  change B v w ∈ T
  refine Submodule.span_induction₂ (p := fun v w _ _ => B v w ∈ T)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv hw
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    have h := pureBracketGrade_word_dot B X Y (.bracket a b)
    change B (pureWordEvalDot B X Y a) (pureWordEvalDot B X Y b) ∈
      pureBracketGradeDot B X Y ((pureWordDegreeDot a).1+(pureWordDegreeDot b).1,
        (pureWordDegreeDot a).2+(pureWordDegreeDot b).2) at h
    rw [ha,hb] at h
    exact h
  · intro y hy
    simp only [map_zero,LinearMap.zero_apply]
    exact T.zero_mem
  · intro x hx
    rw [map_zero]
    exact T.zero_mem
  · intro x y z hx hy hz h1 h2
    simp only [map_add,LinearMap.add_apply]
    exact T.add_mem h1 h2
  · intro x y z hx hy hz h1 h2
    rw [map_add]
    exact T.add_mem h1 h2
  · intro r x y hx hy hxy
    simp only [map_smul,LinearMap.smul_apply]
    exact T.smul_mem r hxy
  · intro r x y hx hy hxy
    rw [map_smul]
    exact T.smul_mem r hxy

#print axioms pureBracketGrade_word_dot
#print axioms pureBracketGrade_first_dot
#print axioms pureBracketGrade_second_dot
#print axioms pureBracketGrade_bracket_dot
end Wigner.SupplementPV.AnalyticWordControlDot
