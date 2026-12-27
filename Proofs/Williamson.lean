module
public import MatrixEnergy
public import QFrame

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
/-- Williamson congruence for an arbitrary real positive definite matrix.
The proof is direct, in the Q-inner product; no upstream Williamson axiom
or theorem is assumed. -/
theorem matrix_williamson {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (h:Q.PosDef) :
    ∃ (r:Fin d→ℝ) (S:Matrix (JIx d) (JIx d) ℝ), (∀i,0<r i) ∧ S∈Matrix.symplecticGroup (Fin d) ℝ ∧
      Q=Sᵀ*frameDiag r*S := by
  obtain ⟨f⟩:=metric_frame_exists Q h
  let M:=frameMat f
  have hm : M∈Matrix.symplecticGroup (Fin d) ℝ := frame_symplectic f h
  have hu:=SymplecticGroup.symplectic_det hm
  have hut : IsUnit Mᵀ.det := by simpa using hu
  let g:Matrix.symplecticGroup (Fin d) ℝ:=⟨M,hm⟩
  refine ⟨f.r,M⁻¹,f.pos,?_,?_⟩
  · rw [←SymplecticGroup.coe_inv' g]; exact (g⁻¹).property
  · rw [←frame_diagonal f h]; change Q=(M⁻¹)ᵀ*(Mᵀ*Q*M)*M⁻¹
    rw [Matrix.transpose_nonsing_inv,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Mᵀ hut,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv M hu,Matrix.mul_one]
#print axioms matrix_williamson
#print axioms diag_energy
end
end Flandrin
