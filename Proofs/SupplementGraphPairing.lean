module
public import SupplementGraphSecond

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem symmetric_ext_scalar {F G : Mat d →ₗ[ℝ] ℂ}
    (h : ∀ s, F (Matrix.vecMulVec s s) = G (Matrix.vecMulVec s s))
    {Q : Mat d} (hq : Q.IsSymm) : F Q = G Q := by
  have he (s t : Phase d) : F (Matrix.vecMulVec s t + Matrix.vecMulVec t s) =
      G (Matrix.vecMulVec s t + Matrix.vecMulVec t s) := by
    have hq : Matrix.vecMulVec s t + Matrix.vecMulVec t s = Matrix.vecMulVec (s+t) (s+t) -
        Matrix.vecMulVec s s - Matrix.vecMulVec t t := by
      ext i j
      simp [Matrix.vecMulVec_apply]
      ring
    rw [hq,map_sub,map_sub,map_sub,map_sub,h,h,h]
  have hs : Q+Q = ∑ i, (Matrix.vecMulVec (basis i) (Q i) +
      Matrix.vecMulVec (Q i) (basis i)) := by
    ext j k
    rw [Matrix.add_apply,Matrix.sum_apply]
    simp only [Matrix.add_apply,Matrix.vecMulVec_apply,basis,Finset.sum_add_distrib]
    simp [Pi.single_apply,hq.apply j k]
  have hc : F (Q+Q) = G (Q+Q) := by
    rw [hs,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => he _ _
  rw [map_add,map_add,←two_smul ℝ,←two_smul ℝ] at hc
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) hc

def contract (L : Mat d) : Mat d →ₗ[ℝ] ℝ where
  toFun R := ∑ i, ∑ j, L i j * R i j
  map_add' := by
    intro A B
    simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem contract_rank (L : Mat d) (s : Phase d) :
    contract L (Matrix.vecMulVec s s) = qdot L s s := by
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMulVec_apply,qdot,
    Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def evaluation (hd : 0 < d) (U : Lift d) (x : FockH d) (v : PhysicalH d) :
    Mat d →ₗ[ℝ] ℂ where
  toFun Q := ⟪v,U (synth d (phi hd Q x))⟫
  map_add' := by
    intro A B
    rw [map_add,FunLike.coe_add,Pi.add_apply,map_add,map_add,inner_add_right]
  map_smul' := by
    intro c A
    rw [map_smul,FunLike.coe_smul,Pi.smul_apply,map_smul]
    erw [←Complex.coe_smul,map_smul,inner_smul_right,Complex.real_smul]
    rfl

def formula (L : Mat d) (z w : Params d) : Mat d →ₗ[ℝ] ℂ where
  toFun R := (factor L:ℂ) * (I/2 * contract L R * element L z w + pool L z w (quadPush L R))
  map_add' := by
    intro A B
    simp only [quadPush,Matrix.mul_add,Matrix.add_mul,map_add,ofReal_add]
    ring
  map_smul' := by
    intro c A
    simp only [quadPush,Matrix.mul_smul,Matrix.smul_mul,map_smul,smul_eq_mul,
      Complex.real_smul,ofReal_mul,RingHom.id_apply]
    ring

theorem Calibrated.eval {L : Mat d} {U : Lift d} (h : Calibrated L U) (hd : 0 < d)
    (z w : Params d) {R : Mat d} (hr : R.IsSymm) :
    ⟪packetLp w,U (synth d (phi hd R (xPacket z)))⟫ = formula L z w R := by
  apply symmetric_ext_scalar (F := evaluation hd U (xPacket z) (packetLp w)) _ hr
  intro s
  change ⟪packetLp w,U (syn d (phi hd _ (xPacket z)))⟫ = _
  rw [phi_square,FunLike.coe_smul,Pi.smul_apply,map_smul,map_smul,inner_smul_right]
  change _ * ⟪packetLp w,U (synth d _)⟫ = _
  rw [h.second]
  simp only [formula,LinearMap.coe_mk,AddHom.coe_mk,contract_rank]
  ring

#print axioms Calibrated.eval
end Flandrin.Graph
