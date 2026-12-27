module
public import SupplementGraphStrongPath

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {S T A B : Mat d} {U V : ℝ → Lift d} {hd : 0 < d} {t : ℝ}

theorem inv_sympl (h : S ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    S⁻¹ ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  let X : Matrix.symplecticGroup (Fin d) ℝ := ⟨S,h⟩
  rw [show S⁻¹ = (↑X⁻¹ : Mat d) from (SymplecticGroup.coe_inv' X).symm]
  exact (X⁻¹).property

theorem push_symm (T : Mat d) (h : B.IsSymm) : (push T B).IsSymm := by
  unfold push Matrix.IsSymm
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h.eq,Matrix.mul_assoc]

theorem push_mul (S T B : Mat d) : push S (push T B) = push (S*T) B := by
  simp only [push,Matrix.mul_inv_rev,Matrix.transpose_mul,Matrix.mul_assoc]

structure BodyAt (hd : 0 < d) (U : ℝ → Lift d) (S A : Mat d) (t : ℝ) : Prop where
  strong : StrongAt U t
  sympl : S ∈ Matrix.symplecticGroup (Fin d) ℝ
  cov : Covers (U t) S⁻¹
  symm : A.IsSymm
  deriv : ∀ x, HasDerivAt (fun s => U s (embed hd x)) (I • U t (symbol hd A x)) t

structure LeftAt (hd : 0 < d) (U : ℝ → Lift d) (S A : Mat d) (t : ℝ) : Prop where
  strong : StrongAt U t
  sympl : S ∈ Matrix.symplecticGroup (Fin d) ℝ
  cov : Covers (U t) S⁻¹
  symm : A.IsSymm
  deriv : ∀ x, ∃ y, U t (embed hd x) = embed hd y ∧
    HasDerivAt (fun s => U s (embed hd x)) (I • symbol hd A y) t

theorem BodyAt.left (h : BodyAt hd U S A t) :
    LeftAt hd U S (push S A) t := by
  refine ⟨h.strong,h.sympl,h.cov,push_symm _ h.symm,fun x => ?_⟩
  have he := h.cov.embed_promote hd x
  refine ⟨_,he.symm,?_⟩
  have hx := h.deriv x
  rw [h.cov.symbol_map (inv_sympl h.sympl) hd h.symm _ _ he.symm] at hx
  exact hx

theorem BodyAt.inverse (h : BodyAt hd U S A t) :
    LeftAt hd (fun s => (U s).symm) S⁻¹ (-A) t := by
  have hi := SymplecticGroup.symplectic_det (inv_sympl h.sympl)
  have hc := h.cov.inverse hi
  refine ⟨h.strong.symm,inv_sympl h.sympl,hc,h.symm.neg,fun x => ?_⟩
  have he := hc.embed_promote hd x
  refine ⟨_,he.symm,?_⟩
  have hh := h.strong.inverse (h.deriv (promote hd (U t).symm S⁻¹⁻¹ x))
  rw [he,LinearIsometryEquiv.apply_symm_apply,map_smul,
    LinearIsometryEquiv.symm_apply_apply] at hh
  rw [map_neg,FunLike.coe_neg,Pi.neg_apply,smul_neg]
  exact hh

#print axioms BodyAt.inverse
end Flandrin.Graph
