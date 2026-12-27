module
public import SupplementGraphMono

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

def weight (b : Fin d → ℂ) (p : Mode d) :=
  if p.1 then (Real.sqrt 2:ℂ) * b p.2 else -(Real.sqrt 2:ℂ) * conj (b p.2)

theorem annihilate (z : Fin d → ℂ) (k : OccupationDot d) (i : Fin d) :
    raw (false,i) (gammaCoeff z) k = (Real.sqrt 2:ℂ) * z i * gammaCoeff z k := by
  simp only [raw,ladderValidDot,Bool.false_eq_true,ite_false,ite_true,ladderCoeffDot,
    ladderCoeffNatDot,ladderPredDot,Nat.cast_add,Nat.cast_one]
  rw [gamma_update,gamma_split z k i,mul_left_comm,mono_raise]
  ring

theorem create (z : Fin d → ℂ) (k : OccupationDot d) (i : Fin d) :
    raw (true,i) (gammaCoeff z) k = (Real.sqrt (k i):ℂ) *
      ((∏ j ∈ Finset.univ.erase i, mono (k j) (z j)) * mono (k i-1) (z i)) := by
  by_cases h : 0 < k i
  · simp [raw,ladderValidDot,h,ladderCoeffDot,ladderCoeffNatDot,ladderPredDot,gamma_update]
  · have he : k i = 0 := by omega
    simp [raw,ladderValidDot,he]

theorem gamma_diff (z b : Fin d → ℂ) (k : OccupationDot d) (t : ℝ) :
    HasDerivAt (fun u => gammaCoeff (affine z b u) k)
      (∑ i, weight b (true,i) * raw (true,i) (gammaCoeff (affine z b t)) k) t := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun (i : Fin d) _ => mono_diff (k i) (z i) (b i) t)
  convert h using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [create,smul_eq_mul]
  simp only [weight,ite_true,affine]
  ring

def exponent (z b : Fin d → ℂ) (t : ℝ) :=
  ∑ i, (-(t:ℂ)^2 * b i * conj (b i) - 2*(t:ℂ)*conj (b i)*z i)

theorem exponent_diff (z b : Fin d → ℂ) (t : ℝ) :
    HasDerivAt (exponent z b)
      (∑ i, -2*conj (b i)*affine z b t i) t := by
  unfold exponent
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_id' t).ofReal_comp
  have hp := ((((h.fun_pow 2).neg.mul_const (b i)).mul_const (conj (b i)))).sub
    (((h.const_mul 2).mul_const (conj (b i))).mul_const (z i))
  convert hp using 1
  simp only [affine,ofReal_one,Nat.cast_ofNat]
  ring

#print axioms gamma_diff
end Flandrin.Graph
