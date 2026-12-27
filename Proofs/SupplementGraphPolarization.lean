module
public import SupplementGraphRank
public import SupplementGraphCoefficients

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem symmetric_ext {F G : Mat d →ₗ[ℝ] PhysicalH d}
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

def phi_map (hd : 0 < d) (M : Mat d) (x : FockH d) : Mat d →ₗ[ℝ] PhysicalH d where
  toFun Q := syn d (phi hd (M * Q * Mᵀ) x)
  map_add' := by
    intro Q S
    rw [Matrix.mul_add,Matrix.add_mul,map_add,FunLike.coe_add,Pi.add_apply,map_add]
  map_smul' := by
    intro c Q
    rw [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,map_smul,FunLike.coe_smul,Pi.smul_apply]
    exact (synth d).map_smul _ _

theorem Covers.symbol_map {U : Lift d} {M : Mat d} (h : Covers U M)
    (hm : M ∈ Matrix.symplecticGroup (Fin d) ℝ) (hd : 0 < d)
    {Q : Mat d} (hq : Q.IsSymm) (x y : FockH d) (hx : U (embed hd x) = embed hd y) :
    U (symbol hd Q x) = symbol hd (Mᵀ * Q * M) y := by
  have hs : (rotate (Mᵀ * Q * M)).IsSymm := by
    unfold rotate Matrix.IsSymm
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hq.eq,Matrix.mul_assoc]
  have he := symmetric_ext (F := (realLift U).toLinearEquiv.toLinearMap.comp (phi_map hd M x))
    (G := phi_map hd 1 y) (fun s => by
      change U (syn d (phi hd (M * _ * Mᵀ) x)) = syn d (phi hd (1 * _ * (1 : Mat d)ᵀ) y)
      rw [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
      exact h.rank_map hd s x y hx) hs
  change U (syn d (phi hd (M * _ * Mᵀ) x)) = syn d (phi hd (1 * _ * (1 : Mat d)ᵀ) y) at he
  rw [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one,←rotate_pull hm] at he
  exact he

#print axioms Covers.symbol_map
end Flandrin.Graph
