module
public import SupplementGraphCCR

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
open FixedCount.Oscillator

def quant (hd : 0 < d) (M : Mat d) (a : Fin d → ℝ) : End d :=
  (-1/4:ℂ) • ∑ i, (a i:ℂ) •
    (square hd (M *ᵥ basis (.inl i)) + square hd (M *ᵥ basis (.inr i)))

theorem quant_diag (hd : 0 < d) (a : Fin d → ℝ) (v : FockH d) (k : OccupationDot d) :
    quant hd 1 a v k = (ratio a k:ℂ) * v k := by
  simp only [quant,Matrix.one_mulVec,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,FunLike.coe_sum,
    Finset.sum_apply,FunLike.coe_add,Pi.add_apply,axis_pair]
  simp only [oscillatorGraphEmbeddingDot,spectralGraphEmbedding_apply_dot,ratio,energy,
    ofReal_div,ofReal_sum,ofReal_mul,ofReal_add,ofReal_ofNat,ofReal_one,ofReal_natCast]
  rw [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem quant_one (hd : 0 < d) (v : FockH d) : quant hd 1 1 v = v := by
  ext k
  rw [quant_diag]
  have he : energy 1 k = oscillatorWeightDot d k := by
    unfold energy oscillatorWeightDot
    simp only [Pi.one_apply,mul_one,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  rw [ratio,he,div_self (zero_lt_one.trans_le (oscillatorWeight_ge_one_dot d hd k)).ne',
    ofReal_one,one_mul]

def syn (d : ℕ) : FockH d →L[ℂ] PhysicalH d :=
  (supplementBargmannEquivDot d).symm.toContinuousLinearEquiv.toContinuousLinearMap

def emb (hd : 0 < d) : FockH d →L[ℂ] PhysicalH d :=
  (syn d).comp (oscillatorGraphEmbeddingDot d hd)

set_option maxHeartbeats 500000 in
theorem Covers.quadratic {U : Lift d} {M : Mat d} (h : Covers U M) (hd : 0 < d)
    (a : Fin d → ℝ) (z w : Fin d → ℂ) :
    ⟪U (syn d (quant hd M a (xPacket z))),embed hd (xPacket w)⟫ =
    ⟪U (embed hd (xPacket z)),syn d (quant hd 1 a (xPacket w))⟫ := by
  rw [embed_packet,embed_packet]
  simp only [quant,Matrix.one_mulVec,FunLike.coe_smul,Pi.smul_apply,FunLike.coe_sum,
    Finset.sum_apply,FunLike.coe_add,Pi.add_apply,map_smul,map_add,map_sum,
    inner_sum,sum_inner,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    map_div₀,map_neg,map_one,map_ofNat,conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * (⟪U (synth d _),_⟫ + ⟪U (synth d _),_⟫) = _
  rw [h.second,h.second]
  rfl

#print axioms Covers.quadratic
end Flandrin.Graph
