module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperOneDenseNegativeIndex
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Literal Schwartz / L² bridge in the proof of Paper I Theorem 3.1

OUR-ADAPTATION of Ryan Kielhorn's exact 83-page Paper I PDF version 0,
p.20 (first paragraph of proof of Theorem 3.1). This specialization
uses the actual dense and injective map Schwartz(R,C) → L²(R,C),
not a hypothetical dense finite test family. The given form B
is the paper's complementary Schwartz form, with its precise
first-slot-linear pairing equality to the bounded operator 1−A.

The bounded self-adjoint A and exact equality of B with the
Schwartz restriction of 1−A are explicit inputs, corresponding
to the cited Trapasso planar boundedness and actual full Wigner
pairing. The epigraph classification and the derivation of B
from the strict subgraph remain separate. The source makes the
spectral conclusion for every such A without compactness, point
spectrum, or finite-rank hypotheses; in particular unbounded
negative index means infinite-dimensional projection range, not
infinitely many eigenvalues.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open MeasureTheory Wigner.NegativeCorrection
open scoped SchwartzMap InnerProductSpace ENNReal

abbrev paperOneWaveSpaceDot := MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)
abbrev paperOneSchwartzSpaceDot := 𝓢(ℝ,ℂ)

/-- Literal Schwartz L² embedding with the same Lebesgue measure
and exponent as the Wigner sources. -/
def paperOneSchwartzEmbeddingDot :
    paperOneSchwartzSpaceDot →ₗ[ℂ] paperOneWaveSpaceDot :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap

@[simp] theorem paperOneSchwartzEmbedding_apply_dot (u : paperOneSchwartzSpaceDot) :
    paperOneSchwartzEmbeddingDot u =
      u.toLp 2 (volume : Measure ℝ) := rfl

theorem paperOneSchwartzEmbedding_injective_dot :
    Function.Injective paperOneSchwartzEmbeddingDot := by
  exact SchwartzMap.injective_toLp (p:=2) (by simp : (2:ℝ≥0∞) ≠ 0) (volume : Measure ℝ)

theorem paperOneSchwartzEmbedding_dense_dot :
    DenseRange paperOneSchwartzEmbeddingDot := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (p:=2) ENNReal.ofNat_ne_top
  change DenseRange (fun u : paperOneSchwartzSpaceDot => u.toLp 2 (volume : Measure ℝ)) at hd ⊢
  exact hd

/-- Exact spectral-projection observation used by the printed proof.
The same B and A must satisfy the actual Schwartz pairing. For
each k, the original IndexLE bound is equivalent to a genuine
Cardinal bound on the range of the open upper-one projection.
No finite-dimensional premise is used in this equivalence. -/
theorem paperOne_theoremThreeOne_spectralBridge_dot
    (A : paperOneWaveSpaceDot →L[ℂ] paperOneWaveSpaceDot)
    (hA : IsSelfAdjoint A)
    (B : paperOneSchwartzSpaceDot →ₗ[ℂ] paperOneSchwartzSpaceDot →ₗ⋆[ℂ] ℂ)
    (hPairing : ∀ u v : paperOneSchwartzSpaceDot,
      B u v = inner ℂ (v.toLp 2 (volume : Measure ℝ))
        ((1-A) (u.toLp 2 (volume : Measure ℝ)))) :
    (∀ k : ℕ, IndexLE B k ↔
      Module.rank ℂ (aboveOneSpectralProjectionDot A).range ≤ (k : Cardinal)) ∧
    ((∀ k : ℕ, ¬ IndexLE B k) ↔
      ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) ∧
    (IndexLE B 0 ↔ A ≤ 1) := by
  let T : paperOneWaveSpaceDot →L[ℂ] paperOneWaveSpaceDot := 1-A
  have hT : IsSelfAdjoint T := by
    change ContinuousLinearMap.adjoint (1-A) = 1-A
    have hAdj : ContinuousLinearMap.adjoint A = A := hA
    rw [map_sub,ContinuousLinearMap.adjoint_one,hAdj]
  have hP : ∀ u v, B u v =
      inner ℂ (paperOneSchwartzEmbeddingDot v) (T (paperOneSchwartzEmbeddingDot u)) :=
    hPairing
  have hDense := paperOneSchwartzEmbedding_dense_dot
  refine ⟨?_,?_,?_⟩
  · intro k
    exact dense_indexLE_iff_negativeProjection_rank_dot T
      paperOneSchwartzEmbeddingDot B hP hT hDense k
  · exact dense_no_finite_index_iff_infinite_projection_dot T
      paperOneSchwartzEmbeddingDot B hP hT hDense
  · have hz := dense_indexZero_iff_operator_nonneg_dot T
      paperOneSchwartzEmbeddingDot B hP hT hDense
    exact hz.trans ⟨fun ht => ContinuousLinearMap.le_def.mpr
        (ContinuousLinearMap.nonneg_iff_isPositive.mp ht),
      fun ht => ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.le_def.mp ht)⟩

/-- The exact infinite-dimensional alternative of Theorem 3.1
after its geometric proof has established no finite upper bound
on the complementary Schwartz form's negative index. -/
theorem paperOne_infiniteIndex_upperOne_projection_dot
    (A : paperOneWaveSpaceDot →L[ℂ] paperOneWaveSpaceDot)
    (hA : IsSelfAdjoint A)
    (B : paperOneSchwartzSpaceDot →ₗ[ℂ] paperOneSchwartzSpaceDot →ₗ⋆[ℂ] ℂ)
    (hPairing : ∀ u v : paperOneSchwartzSpaceDot,
      B u v = inner ℂ (v.toLp 2 (volume : Measure ℝ))
        ((1-A) (u.toLp 2 (volume : Measure ℝ))))
    (hIndex : ∀ k : ℕ, ¬ IndexLE B k) :
    ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range :=
  (paperOne_theoremThreeOne_spectralBridge_dot A hA B hPairing).2.1.mp hIndex

#print axioms paperOneSchwartzEmbedding_apply_dot
#print axioms paperOneSchwartzEmbedding_injective_dot
#print axioms paperOneSchwartzEmbedding_dense_dot
#print axioms paperOne_theoremThreeOne_spectralBridge_dot
#print axioms paperOne_infiniteIndex_upperOne_projection_dot
end Wigner.PaperOneSpectral
