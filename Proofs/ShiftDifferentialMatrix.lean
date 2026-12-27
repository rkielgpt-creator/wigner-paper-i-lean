module
public import LocalShiftPhysical
public import SupplementGraphFrame
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-! The moving graph operator is a linear function of the matrix.
The Williamson frame may be chosen independently at every parameter.
Only the matrix curve is differentiated. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator Set
open scoped ComplexInnerProductSpace Matrix Matrix.Norms.Operator

variable {d : ℕ} {hd : 0 < d} {c C R M : ℝ}

theorem symmetric_derivative (B : ℝ → FockH d →L[ℝ] PhysicalH d)
    (h : ∀ t, Symmetric hd (B t)) {t : ℝ} {T : FockH d →L[ℝ] PhysicalH d}
    (ht : HasDerivAt B T t) : Symmetric hd T := by
  intro x y
  have hl := (hasDerivAt_const t (embed hd x)).inner ℂ
    (ht.clm_apply (hasDerivAt_const t y))
  have hr := (ht.clm_apply (hasDerivAt_const t x)).inner ℂ
    (hasDerivAt_const t (embed hd y))
  have he : (fun s => ⟪embed hd x,B s y⟫) = fun s => ⟪B s x,embed hd y⟫ :=
    funext fun s => h s x y
  rw [he] at hl
  simpa using hl.unique hr

abbrev ShiftMatrix (d : ℕ) := Matrix (JIx d) (JIx d) ℝ
abbrev OperatorMap (d : ℕ) := ShiftMatrix d →ₗ[ℝ] (FockH d →L[ℝ] PhysicalH d)

def MatrixResolution (hd : 0 < d) (A : OperatorMap d) (c C R : ℝ) : Prop :=
  ∀ Q : ShiftMatrix d, Q.PosDef → Sandwich Q c C →
    ∃ B : GraphEquiv d, Resolves hd B R ∧ B.toContinuousLinearMap = A Q

section
variable {D H : Type*} [NormedAddCommGroup D] [NormedAddCommGroup H]
  [NormedSpace ℝ D] [NormedSpace ℝ H] [FiniteDimensional ℝ D]

def graphMapNorm (A : D →ₗ[ℝ] H) := ‖A.toContinuousLinearMap‖

theorem graphMapBound (A : D →ₗ[ℝ] H) (x : D) (hm : ‖x‖ ≤ M) :
    ‖A x‖ ≤ graphMapNorm A * M :=
  (A.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

end

def slopeCost (A : OperatorMap d) (M : ℝ) : ℝ :=
  graphMapNorm (D := ShiftMatrix d) (H := FockH d →L[ℝ] PhysicalH d) A * M

theorem MatrixResolution.differential {A : OperatorMap d} (hA : MatrixResolution hd A c C R)
    (Q D : ℝ → ShiftMatrix d)
    (hp : ∀ t, (Q t).PosDef) (hq : ∀ t, Sandwich (Q t) c C)
    (hdQ : ∀ t, HasDerivAt Q (D t) t) (hc : Continuous D) (hm : ∀ t, ‖D t‖ ≤ M)
    {u : ℝ → PhysicalH d} {a : ℝ}
    (h : ∀ t ∈ Icc (-4:ℝ) 4, ∃ x, embed hd x = u t ∧
      HasDerivAt u ((Complex.I*(a:ℂ)) • A (Q t) x) t) :
    ShiftDifferential hd u a R (slopeCost A M) := by
  choose B hB he using fun t => hA (Q t) (hp t) (hq t)
  let L := A.toContinuousLinearMap
  have hd' (t : ℝ) : HasDerivAt (fun s => A (Q s)) (A (D t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hdQ t)
  have hs (t : ℝ) : Symmetric hd (A (Q t)) := by
    rw [← he t]
    exact (hB t).symmetric
  refine ⟨B,fun t => A (D t),hB,?_,L.continuous.comp hc,
    fun t => symmetric_derivative _ hs (hd' t),?_,?_⟩
  · simp_rw [he]
    exact hd'
  · exact fun t => graphMapBound (D := ShiftMatrix d) (H := FockH d →L[ℝ] PhysicalH d)
      A (D t) (hm t)
  · intro t ht
    obtain ⟨x,hx,hder⟩ := h t ht
    refine ⟨x,hx,?_⟩
    rw [← he t] at hder
    exact hder

#print axioms symmetric_derivative
#print axioms MatrixResolution.differential
end Flandrin.Graph
