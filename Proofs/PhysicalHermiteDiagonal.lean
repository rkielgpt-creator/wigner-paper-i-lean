module
public import HermitePairReduction
public import TorusLaguerre

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset Filter
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
noncomputable section
theorem physicalHermite_diagonal {d:ℕ} (k:Fin d→ℕ) (q p:Xspace d) :
    wignerN (physicalHermite k) (physicalHermite k) q p =
    (((Real.pi⁻¹)^d * ∏i,radial (k i) 1 ((q i)^2+(p i)^2):ℝ):ℂ) := by
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,←inner_conj_symm]
  change _ * conj (reflectedCoord q p k (physicalHermite k)) = _
  rw [reflectedCoord_hermite]
  have h (i:Fin d) : (∫t,diagonalChar q p k i t ∂AddCircle.haarAddCircle)=
      (((-1:ℝ)^(k i)*laguerre (k i) (2*((q i)^2+(p i)^2)):ℝ):ℂ) :=
    diagonal_lag_char (k i) (q i) (p i)
  simp_rw [h]
  simp only [gaussianFactor,map_mul,map_prod,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_inv,radial,one_mul,mul_one]
  simp only [←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  rw [show -(q i)^2-(p i)^2 = -((q i)^2+(p i)^2) by ring]
  push_cast; simp only [map_pow,map_neg,map_one];ring
#print axioms physicalHermite_diagonal
end
end Flandrin