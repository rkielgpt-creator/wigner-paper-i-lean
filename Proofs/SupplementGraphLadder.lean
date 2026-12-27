module
public import SupplementGraphCore

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

abbrev Mode (d : ℕ) := Bool × Fin d
abbrev Seq (d : ℕ) := OccupationDot d → ℂ
abbrev End (d : ℕ) := FockH d →L[ℂ] FockH d

def raw (p : Mode d) (v : Seq d) (k : OccupationDot d) : ℂ := by
  classical
  exact if ladderValidDot p.1 p.2 k then
    (ladderCoeffDot p.1 p.2 k:ℂ) * v (ladderPredDot p.1 p.2 k) else 0

def lin (w : Mode d → ℂ) (v : Seq d) (k : OccupationDot d) :=
  ∑ p, w p * raw p v k

def pair (hd : 0 < d) (w u : Mode d → ℂ) : End d :=
  ∑ p : Mode d, ∑ q : Mode d, (w p * u q) • twoLadderGraphOpDot hd p.1 q.1 p.2 q.2

theorem raw_lin (u : Mode d → ℂ) (v : Seq d) (p : Mode d) (k : OccupationDot d) :
    raw p (lin u v) k = ∑ q, u q * raw p (raw q v) k := by
  classical
  by_cases h : ladderValidDot p.1 p.2 k
  · simp only [lin,raw,ite_eq_left h,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [raw,h]

theorem two_raw (hd : 0 < d) (p q : Mode d) (v : FockH d) (k : OccupationDot d) :
    twoLadderGraphOpDot hd p.1 q.1 p.2 q.2 v k =
      raw p (raw q (oscillatorGraphEmbeddingDot d hd v)) k := by
  classical
  rw [twoLadderGraphOp_apply_dot]
  by_cases hp : ladderValidDot p.1 p.2 k
  · by_cases hq : ladderValidDot q.1 q.2 (ladderPredDot p.1 p.2 k)
    · simp only [partialShiftCoeffDot,Set.mem_ofPred_eq,twoLadderValidDot,hp,hq,and_self,
        dite_true,twoLadderGraphCoeffDot,twoLadderSourceDot,raw,ite_true,
        oscillatorGraphEmbeddingDot,spectralGraphEmbedding_apply_dot,ofReal_mul,ofReal_div]
      ring
    · simp [raw,hp,hq,partialShiftCoeffDot,twoLadderValidDot]
  · simp [raw,hp,partialShiftCoeffDot,twoLadderValidDot]

theorem pair_apply (hd : 0 < d) (w u : Mode d → ℂ) (v : FockH d) (k : OccupationDot d) :
    pair hd w u v k = lin w (lin u (oscillatorGraphEmbeddingDot d hd v)) k := by
  simp only [pair,FunLike.coe_sum,
    Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,two_raw]
  rw [lin]
  apply Finset.sum_congr rfl
  intro p _
  rw [raw_lin,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

#print axioms pair_apply
end Flandrin.Graph
