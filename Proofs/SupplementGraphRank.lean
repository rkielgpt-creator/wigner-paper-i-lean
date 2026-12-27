module
public import SupplementGraphSymbol

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem Covers.weak_square {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (s : Phase d) (x y : FockH d) :
    ⟪U (synth d (square hd (M *ᵥ s) x)),embed hd y⟫ =
    ⟪U (embed hd x),synth d (square hd s y)⟫ := by
  apply packet_ext hd (F := emb hd) (G := (syn d).comp (square hd s))
  intro w
  let u := U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∀ z, ⟪emb hd (xPacket w),u (syn d (square hd (M *ᵥ s) (xPacket z)))⟫ =
      ⟪syn d (square hd s (xPacket w)),u (emb hd (xPacket z))⟫ := by
    intro z
    have ht := h.second hd s z w
    rw [←embed_packet hd w,←embed_packet hd z] at ht
    have hh := congrArg conj ht
    simp only [inner_conj_symm] at hh
    exact hh
  have hh := packet_ext hd (F := u.comp ((syn d).comp (square hd (M *ᵥ s))))
    (G := u.comp (emb hd)) he x
  have hh2 := congrArg conj hh
  simp only [inner_conj_symm] at hh2
  exact hh2

theorem Covers.square_map {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (s : Phase d) (x y : FockH d) (hx : U (embed hd x) = embed hd y) :
    U (synth d (square hd (M *ᵥ s) x)) = synth d (square hd s y) := by
  apply embed_ext hd
  intro z
  have hi : Covers (LinearIsometryEquiv.refl ℂ (PhysicalH d)) 1 := by
    intro u v w
    rw [Matrix.one_mulVec]
    rfl
  rw [h.weak_square,hx]
  have he := hi.weak_square hd s y z
  rw [Matrix.one_mulVec] at he
  exact he.symm

theorem Covers.rank_map {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (s : Phase d) (x y : FockH d) (hx : U (embed hd x) = embed hd y) :
    U (syn d (phi hd (M * Matrix.vecMulVec s s * Mᵀ) x)) =
    syn d (phi hd (Matrix.vecMulVec s s) y) := by
  have he : M * Matrix.vecMulVec s s * Mᵀ = Matrix.vecMulVec (M *ᵥ s) (M *ᵥ s) := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.transpose_apply,
      Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,phi_square,phi_square,FunLike.coe_smul,FunLike.coe_smul,Pi.smul_apply,
    Pi.smul_apply,map_smul,map_smul,map_smul]
  exact congrArg ((-1/4:ℂ) • ·) (h.square_map hd s x y hx)

#print axioms Covers.rank_map
end Flandrin.Graph
