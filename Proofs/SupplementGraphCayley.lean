module
public import SupplementGraphElement

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {L : Mat d}

theorem cayley_det_sign (h : L.IsSymm) :
    (1 - paperJ d * L).det = (1 + paperJ d * L).det := by
  have ht : (paperJ d)ᵀ = -paperJ d := by rw [paperJ_eq,Matrix.transpose_neg,Matrix.J_transpose]
  rw [←Matrix.det_transpose,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
    h.eq,ht,Matrix.mul_neg,sub_neg_eq_add,Matrix.det_one_add_mul_comm]

theorem cayley_symplectic (h : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) :
    cayley L ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  let A := paperJ d * L
  let J := Matrix.J (Fin d) ℝ
  have ha : A*J + J*Aᵀ = 0 := by
    simp only [A,J,paperJ_eq,Matrix.transpose_mul,h.eq,Matrix.transpose_neg,
      Matrix.J_transpose,neg_neg,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,neg_add_cancel]
  have he : (1+A)*J*(1+A)ᵀ = (1-A)*J*(1-A)ᵀ := by
    rw [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_one]
    linear_combination (norm := noncomm_ring) 2*ha
  have hu : (1-A)⁻¹*(1-A) = 1 := Matrix.nonsing_inv_mul _ hi
  rw [SymplecticGroup.mem_iff]
  change ((1-A)⁻¹ * (1+A))*J*((1-A)⁻¹ * (1+A))ᵀ = J
  calc
    _ = (1-A)⁻¹ * ((1+A)*J*(1+A)ᵀ) * ((1-A)⁻¹)ᵀ := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = ((1-A)⁻¹ * (1-A)) * J * ((1-A)⁻¹ * (1-A))ᵀ := by
      rw [he]; simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = J := by rw [hu,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem cayley_eq (hi : IsUnit (1-paperJ d * L).det) (s : Phase d) :
    cayley L *ᵥ s - s = paperJ d *ᵥ L *ᵥ (s+cayley L *ᵥ s) := by
  have hm := Matrix.mul_nonsing_inv _ hi
  have he : (1-paperJ d * L) * cayley L = 1+paperJ d * L := by
    rw [cayley,←Matrix.mul_assoc,hm,Matrix.one_mul]
  have hx := congrArg (fun M : Mat d => M *ᵥ s) he
  simp only [←Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.add_mulVec] at hx
  rw [Matrix.mulVec_add,Matrix.mulVec_add]
  exact sub_eq_iff_eq_add.mpr (by nth_rw 1 [sub_eq_iff_eq_add.mp hx]; abel)

theorem element_lift (h : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) :
    ∃ (U : Lift d) (c : ℂ), Covers U (cayley L)⁻¹ ∧
      ∀ z w, element L z w = c * matrixElement U z w := by
  have hm := cayley_symplectic h hi
  obtain ⟨U,_,hu⟩ := FixedCount.all_symplectic_hasLift (fun hf => hf.quarterTurn)
    (cayley L)⁻¹ (inv_sympl hm)
  let c := element L 0 0 / matrixElement U 0 0
  refine ⟨U,c,hu,?_⟩
  apply diagram_eq (element_entire L) ((matrixElement_entire U).scale c) hm
  intro s
  have he : coherentElement (element L) s (cayley L *ᵥ s) =
      c * coherentElement (matrixElement U) s (cayley L *ᵥ s) := by
    rw [element_graph h (cayley_eq hi s),matrixElement_graph hm hu]
    exact (div_mul_cancel₀ _ (matrixElement_nonzero hm hu)).symm
  unfold coherentElement at he
  rw [mul_left_comm c] at he
  exact mul_left_cancel₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) he

#print axioms element_lift
end Flandrin.Graph
