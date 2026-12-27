module
public import SupplementGraphStripTransfer
public import ShearVacuumOddReduction

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
open InverseCutoff

def shearPencil (d : ℕ) (ε : ℝ) : Mat d :=
  Matrix.fromBlocks 1 ((ε/2) • (1:Matrix (Fin d) (Fin d) ℝ))
    ((ε/2) • (1:Matrix (Fin d) (Fin d) ℝ)) (paperB ε • (1:Matrix (Fin d) (Fin d) ℝ))

theorem shearPencil_eval (ε : ℝ) (z : Phase d) :
    qdot (shearPencil d ε) z z =
      ∑ i, (z (.inl i)^2 + paperB ε * z (.inr i)^2 + ε*z (.inl i)*z (.inr i)) := by
  simp only [qdot,shearPencil,dotProduct,Matrix.mulVec,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.sum_add_distrib]
  ring

theorem shearPencil_positive (d : ℕ) (ε : ℝ) : (shearPencil d ε).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.fromBlocks <;> simp [Matrix.IsHermitian]
  intro z hz
  rw [star_trivial]
  change 0 < qdot (shearPencil d ε) z z
  rw [shearPencil_eval]
  have he (i : Fin d) :
      z (.inl i)^2 + paperB ε * z (.inr i)^2 + ε*z (.inl i)*z (.inr i) =
      (z (.inl i)+ε/2*z (.inr i))^2 + z (.inr i)^2 := by unfold paperB; ring
  simp_rw [he]
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => by positivity))
  intro h
  have hh := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun i _ => add_nonneg (sq_nonneg (z (.inl i)+ε/2*z (.inr i))) (sq_nonneg (z (.inr i))))
  have ht (i : Fin d) : z (.inl i) = 0 ∧ z (.inr i) = 0 := by
    have hv := hh.mp h.symm i (Finset.mem_univ _)
    have hb : z (.inr i) = 0 := by nlinarith [sq_nonneg (z (.inl i)+ε/2*z (.inr i))]
    exact ⟨by simpa [hb] using hv,hb⟩
  apply hz
  funext i
  cases i with
  | inl j => exact (ht j).1
  | inr j => exact (ht j).2

def shearAxis (d : ℕ) (ε : ℝ) := (2*π) • shearPencil d ε

theorem shearAxis_positive (d : ℕ) (ε : ℝ) : (shearAxis d ε).PosDef :=
  (shearPencil_positive d ε).smul (by positivity)

theorem shearAxis_eval (ε : ℝ) (z : PhaseX d) :
    qdot (shearAxis d ε) (splitP d z) (splitP d z) = 2*π*paperQPlus ε z := by
  rw [shearAxis,qdot_scale,shearPencil_eval,paperQPlus,shearS,shearT]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (z i).1^2 + paperB ε*(z i).2^2 + ε*(z i).1*(z i).2 = _
  ring

#print axioms shearAxis_positive
end Flandrin.Graph
