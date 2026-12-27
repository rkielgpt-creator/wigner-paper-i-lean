module
public import SupplementGraphLadder

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

def R (n : ℕ) : ℂ := (Real.sqrt ((2:ℝ)^n / n.factorial) : ℂ)
def mono (n : ℕ) (z : ℂ) := R n * z^n

theorem R_succ (n : ℕ) : (Real.sqrt (n+1) : ℂ) * R (n+1) = (Real.sqrt 2 : ℂ) * R n := by
  unfold R
  rw [←ofReal_mul,←ofReal_mul,←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity)]
  congr 2
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem R_pred (n : ℕ) : R n * n = (Real.sqrt 2:ℂ) * (Real.sqrt n:ℂ) * R (n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_succ,mul_comm (Real.sqrt 2:ℂ),mul_assoc,
      ←R_succ,←mul_assoc,←ofReal_mul,Real.mul_self_sqrt (by positivity)]
    push_cast
    ring

theorem mono_raise (n : ℕ) (z : ℂ) :
    (Real.sqrt (n+1):ℂ) * mono (n+1) z = (Real.sqrt 2:ℂ) * z * mono n z := by
  unfold mono
  rw [←mul_assoc,R_succ,pow_succ]
  ring

def affine (z b : Fin d → ℂ) (t : ℝ) (i : Fin d) := z i + (t:ℂ)*b i

theorem mono_diff (n : ℕ) (z b : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => mono n (z+(u:ℂ)*b))
      ((Real.sqrt 2:ℂ) * b * (Real.sqrt n:ℂ) * mono (n-1) (z+(t:ℂ)*b)) t := by
  have h := (((((hasDerivAt_id' t).ofReal_comp).mul_const b).const_add z).fun_pow n).const_mul
    (R n)
  convert h using 1 <;> try rfl
  unfold mono
  simp only [ofReal_one,one_mul]
  linear_combination -(z + (t:ℂ)*b)^(n-1)*b * R_pred n

theorem gamma_split (z : Fin d → ℂ) (k : OccupationDot d) (i : Fin d) :
    gammaCoeff z k =
      (∏ j ∈ Finset.univ.erase i, mono (k j) (z j)) * mono (k i) (z i) :=
  (Finset.prod_erase_mul _ (fun j => mono (k j) (z j)) (Finset.mem_univ i)).symm

theorem gamma_update (z : Fin d → ℂ) (k : OccupationDot d) (i : Fin d) (n : ℕ) :
    gammaCoeff z (Function.update k i n) =
      (∏ j ∈ Finset.univ.erase i, mono (k j) (z j)) * mono n (z i) := by
  rw [gamma_split z _ i,Function.update_self]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne
    (Finset.mem_erase.mp hj).1])

#print axioms mono_diff
end Flandrin.Graph
