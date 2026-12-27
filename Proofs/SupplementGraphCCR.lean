module
public import SupplementGraphWeak

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

def basis (j : JIx d) : Phase d := Pi.single j 1

theorem raw_down_up (v : Seq d) (k : OccupationDot d) (i : Fin d) :
    raw (false,i) (raw (true,i) v) k = ((k i:ℂ)+1) * v k := by
  simp [raw,ladderValidDot,ladderCoeffDot,ladderCoeffNatDot,ladderPredDot]
  rw [←mul_assoc,←ofReal_mul,Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

theorem raw_up_down (v : Seq d) (k : OccupationDot d) (i : Fin d) :
    raw (true,i) (raw (false,i) v) k = (k i:ℂ) * v k := by
  by_cases h : 0 < k i
  · simp [raw,ladderValidDot,ladderCoeffDot,ladderCoeffNatDot,ladderPredDot,h,
      Nat.sub_add_cancel h]
    rw [←mul_assoc,←ofReal_mul,Real.mul_self_sqrt (by positivity)]
    simp
  · simp [raw,ladderValidDot,show k i = 0 by omega]

theorem lin_basis (v : Seq d) (k : OccupationDot d) (i : Fin d) (c : ℂ) :
    lin (weight (Pi.single i c)) v k =
    (Real.sqrt 2:ℂ)*c*raw (true,i) v k + (-(Real.sqrt 2:ℂ)*conj c)*raw (false,i) v k := by
  rw [lin,Fintype.sum_prod_type,Fintype.sum_bool]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [weight]
    · intro j _ hj; simp [weight,Pi.single_eq_of_ne hj]
    · simp
  · rw [Finset.sum_eq_single i]
    · simp [weight]
    · intro j _ hj; simp [weight,Pi.single_eq_of_ne hj]
    · simp

theorem paramQ (i : Fin d) : param (basis (.inl i)) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j; simp [basis,param,classicalParam]
  · simp [basis,param,classicalParam,h]

theorem paramP (i : Fin d) : param (basis (.inr i)) = Pi.single i I := by
  funext j
  by_cases h : j = i
  · subst j; simp [basis,param,classicalParam]
  · simp [basis,param,classicalParam,h]

theorem lin_double (v : Seq d) (k : OccupationDot d) (i : Fin d) (c : ℂ)
    (p : Mode d) :
    raw p (lin (weight (Pi.single i c)) v) k =
    (Real.sqrt 2:ℂ)*c*raw p (raw (true,i) v) k +
      (-(Real.sqrt 2:ℂ)*conj c)*raw p (raw (false,i) v) k := by
  unfold raw
  split
  · rw [lin_basis]
    unfold raw
    ring
  · ring

theorem axis_pair (hd : 0 < d) (v : FockH d) (k : OccupationDot d) (i : Fin d) :
    square hd (basis (.inl i)) v k + square hd (basis (.inr i)) v k =
      -4 * (2*(k i : ℂ)+1) * oscillatorGraphEmbeddingDot d hd v k := by
  simp only [square,paramQ,paramP,pair_apply]
  rw [lin_basis,lin_basis _ _ _ I]
  simp only [lin_double,raw_down_up,raw_up_down,conj_I,map_one]
  ring_nf
  have hh : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [←ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [I_sq,hh]
  ring

#print axioms axis_pair
end Flandrin.Graph
