module
public import TorusExpMoment
public import Lap

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset
open scoped BigOperators ComplexConjugate
noncomputable section
theorem diagonal_lag_char (n:ℕ) (q p:ℝ) :
    (∫t:TorusOne,Complex.exp ((2*((q:ℂ)-I*p))*phaseMon 1 t)*(((q:ℂ)+I*p)-phaseMon 1 t)^n*conj (phaseMon n t) ∂AddCircle.haarAddCircle) =
    ((-1:ℝ)^n*laguerre n (2*(q^2+p^2)):ℝ) := by
  classical
  rw [circleHermiteCoeff]
  unfold laguerre;push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj':j≤n := by simpa using hj
  have hc : ((q:ℂ)+I*p)*(2*((q:ℂ)-I*p))=2*((q:ℂ)^2+(p:ℂ)^2) := by ring_nf; simp [Complex.I_sq] <;> ring
  have hs : (-1:ℂ)^n * (-1)^j = (-1)^(n-j) := by
    conv_lhs => rw [show n=(n-j)+j by omega,pow_add,mul_assoc,←mul_pow]; simp
  calc
    _ = (-1:ℂ)^(n-j)*(n.choose j:ℂ)*(((q:ℂ)+I*p)*(2*((q:ℂ)-I*p)))^j/(j.factorial:ℂ) := by rw [mul_pow ((q:ℂ)+I*p) (2*((q:ℂ)-I*p)) j];ring
    _ = _ := by rw [hc,←hs,show -(2*((q:ℂ)^2+(p:ℂ)^2))=(-1)*(2*((q:ℂ)^2+(p:ℂ)^2)) by ring,mul_pow (-1:ℂ) _ j]; ring
#print axioms diagonal_lag_char
end
end Flandrin