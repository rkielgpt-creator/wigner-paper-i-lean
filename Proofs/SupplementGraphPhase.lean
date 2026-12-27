module
public import SupplementGraphDouble

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

def omega (s t : Phase d) := s ⬝ᵥ paperJ d *ᵥ t
def lengthSq (s : Phase d) := s ⬝ᵥ s

theorem paperJ_mul (s : Phase d) (i : Fin d) :
    (paperJ d *ᵥ s) (.inl i) = s (.inr i) ∧ (paperJ d *ᵥ s) (.inr i) = -s (.inl i) := by
  simp [paperJ,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]

theorem omega_sum (s t : Phase d) :
    omega s t = ∑ i, (s (.inl i)*t (.inr i) - s (.inr i)*t (.inl i)) := by
  unfold omega dotProduct
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(paperJ_mul t i).1,(paperJ_mul t i).2]
  ring

theorem length_sum (s : Phase d) :
    lengthSq s = ∑ i, (s (.inl i)^2 + s (.inr i)^2) := by
  unfold lengthSq dotProduct
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [sq]

theorem omega_self (s : Phase d) : omega s s = 0 := by
  rw [omega_sum]
  exact Finset.sum_eq_zero fun _ _ => by ring

theorem omega_skew (s t : Phase d) : omega s t = -omega t s := by
  rw [omega_sum,omega_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem param_add (s t : Phase d) : param (s+t) = param s + param t := by
  funext i
  simp [param,classicalParam]
  ring

theorem param_turn (s : Phase d) : param (paperJ d *ᵥ s) = (-I) • param s := by
  funext i
  simp only [param,classicalParam,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    (paperJ_mul s i).1,(paperJ_mul s i).2,ofReal_neg]
  ring_nf
  rw [I_sq]
  ring

def unparam (z : Fin d → ℂ) : Phase d := Sum.elim (fun i => (z i).re) (fun i => (z i).im)

theorem param_unparam (z : Fin d → ℂ) : param (unparam z) = z := by
  funext i
  simp [param,classicalParam,unparam]
  rw [mul_comm I, Complex.re_add_im]

theorem param_injective : Function.Injective (@param d) := by
  have he (x : Phase d) : unparam (param x) = x := by
    ext j
    cases j <;> simp [param,classicalParam,unparam]
  exact Function.LeftInverse.injective he

theorem omega_turn (s : Phase d) : omega s (paperJ d *ᵥ s) = -lengthSq s := by
  rw [omega,Matrix.mulVec_mulVec,paperJ_eq,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.J_squared,
    Matrix.neg_mulVec,Matrix.one_mulVec,dotProduct_neg]
  rfl

#print axioms omega_turn
end Flandrin.Graph
