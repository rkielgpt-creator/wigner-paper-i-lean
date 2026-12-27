module
public import SupplementGraphPairing

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {P Q L : Mat d} {U : Lift d}

theorem body_symm (hp : P.IsSymm) (L : Mat d) : (body P L).IsSymm := by
  unfold body Matrix.IsSymm
  simp only [Matrix.transpose_mul,Matrix.transpose_neg,Matrix.transpose_transpose,
    hp.eq,Matrix.neg_mul,Matrix.mul_assoc]

theorem rotate_symm (hl : L.IsSymm) : (rotate L).IsSymm := by
  unfold rotate Matrix.IsSymm
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hl.eq,Matrix.mul_assoc]

theorem body_push (hl : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) (P : Mat d) :
    quadPush L (rotate (body P L)) = -P := by
  have he : (paperJ d - L) * Matrix.J (Fin d) ℝ = (1 - paperJ d * L)ᵀ := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,hl.eq,paperJ_eq,
      Matrix.transpose_neg,Matrix.J_transpose,neg_neg,Matrix.sub_mul,Matrix.neg_mul,
      Matrix.J_squared,neg_neg]
  let A := (paperJ d - L) * Matrix.J (Fin d) ℝ
  have hA : A * ((1-paperJ d * L)⁻¹)ᵀ = 1 := by
    rw [show A = _ from he,←Matrix.transpose_mul,Matrix.nonsing_inv_mul _ hi,Matrix.transpose_one]
  have hB : (1-paperJ d * L)⁻¹ * Aᵀ = 1 := by
    rw [show A = _ from he,Matrix.transpose_transpose,Matrix.nonsing_inv_mul _ hi]
  calc
    _ = -(A * ((1-paperJ d * L)⁻¹)ᵀ * P * ((1-paperJ d * L)⁻¹ * Aᵀ)) := by
      simp only [quadPush,rotate,body,A,Matrix.transpose_mul,Matrix.neg_mul,Matrix.mul_neg,
        Matrix.mul_assoc]
    _ = -P := by rw [hA,hB,Matrix.one_mul,Matrix.mul_one]

def drift (P L : Mat d) := contract L (rotate (body P L)) / 2

theorem Calibrated.body_eval (h : Calibrated L U) (hd : 0 < d) (hp : P.IsSymm)
    (z w : Params d) :
    ⟪packetLp w,U (symbol hd (body P L) (xPacket z))⟫ =
      (factor L:ℂ) * (I * drift P L * element L z w - pool L z w P) := by
  have he := h.eval hd z w (rotate_symm (body_symm hp L))
  simp only [formula,LinearMap.coe_mk,AddHom.coe_mk,body_push h.symmetric h.regular,map_neg] at he
  change ⟪packetLp w,U (synth d (phi hd (rotate (body P L)) (xPacket z)))⟫ = _
  rw [he,drift]
  push_cast
  ring

#print axioms Calibrated.body_eval
end Flandrin.Graph
