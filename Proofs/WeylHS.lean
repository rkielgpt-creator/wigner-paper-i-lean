module
public import WeylHermite
public import HilbertSchmidtTransfer
public import WalkMask

@[expose] public section

/-!
# The Hilbert-Schmidt identity in the physical Hermite basis
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
We use the basis-independent squared norm from the Airy transfer project.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap ENNReal

open Wigner.Airy Wigner.Strip.Interior

variable {h : ℝ} (hh : 0 < h)

theorem hsSq_of_entries (a : SymbolSpace) (A : WaveSpace →L[ℂ] WaveSpace)
    (entries : ∀ i : ℕ × ℕ, inner ℂ (hermiteLp hh i.2) (A (hermiteLp hh i.1)) =
      inner ℂ (star a) (matrixLp hh i)) :
    hsSq (hermiteBasis hh) A = ENNReal.ofReal ((2*π*h)⁻¹ * ‖a‖ ^ 2) := by
  rw [hsSq_matrix _ (hermiteBasis hh), ← (matrix_parseval hh a).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (matrix_parseval hh a).summable,
    tsum_prod']
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hermiteBasis_coe]
  exact tsum_congr fun i => tsum_congr fun j =>
    congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) (entries (i,j))

theorem compact_of_hsSq (e : HilbertBasis ℕ ℂ WaveSpace)
    (A : WaveSpace →L[ℂ] WaveSpace) {c : ℝ} (hc : 0 ≤ c)
    (ha : hsSq e A = ENNReal.ofReal c) :
    IsCompactOperator A ∧ ‖A‖ ≤ √c := by
  apply compact_norm_of_column_bound
    (C := c) e
  intro s
  rw [← ENNReal.ofReal_le_ofReal_iff hc, ← ha,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact sum_le_tsum _

#print axioms hsSq_of_entries
#print axioms compact_of_hsSq
end Wigner.Walk
