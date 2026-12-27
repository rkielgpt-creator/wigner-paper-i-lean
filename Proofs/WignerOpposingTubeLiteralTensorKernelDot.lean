module
public import ShearSchurData
public import ShearKernel
public import WignerOpposingTubeCoordinatesDot

@[expose] public section

/-! The literal fourfold Cartesian Gaussian identity used when
joining the physical scalar Weyl kernel to the four-dimensional
caustic tube (supplement (4.2), (6.1)--(6.2)).
Only pointwise coefficient, principal half-power and finite product
algebra; no operator identification, norm estimate or cutoff claim. -/

noncomputable section
namespace Wigner.Opposing.Tube

open scoped BigOperators

theorem shear_coeffA_dot (b : ℝ) (s : ℂ) (t : ℝ) :
    Flandrin.Shear.A b s t = coeffA b s t := by
  rw [coeffA_formula]
  unfold Flandrin.Shear.A Flandrin.Shear.P Flandrin.Shear.u uMinus
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem shear_coeffB_dot (b : ℝ) (s : ℂ) (t : ℝ) :
    Flandrin.Shear.B b s t = coeffB b s t := by
  rw [coeffB_formula]
  unfold Flandrin.Shear.B Flandrin.Shear.P Flandrin.Shear.v uPlus
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem shear_coeffC_dot (b : ℝ) (s : ℂ) (t : ℝ) :
    Flandrin.Shear.C b s t = coeffC b s t := by
  rw [coeffC_formula]
  unfold Flandrin.Shear.C Flandrin.Shear.P Flandrin.Shear.u
    Flandrin.Shear.v uMinus uPlus
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The fourth power of the exact scalar prefactor, retaining the
principal complex half-power. Squaring that half-power is legitimate
by the natural-multiple complex-power identity, not a multiplication
law for unrelated complex bases. -/
theorem shear_prefactor_fourth_dot {b : ℝ} {s : ℂ}
    (hb : 0 < b) (hs : 0 < s.re) :
    (Flandrin.Shear.prefactor b s)^4 =
      (4*(Real.pi:ℂ)*(b:ℂ)*s)^(-2:ℤ) := by
  let z : ℂ := (Real.pi:ℂ)/((b:ℂ)*s)
  have hz : (z^(1/2:ℂ))^(2:ℕ) = z := by
    rw [← Complex.cpow_mul_nat]
    norm_num [Complex.cpow_one]
  have hfour : (z^(1/2:ℂ))^(4:ℕ) =
      ((z^(1/2:ℂ))^(2:ℕ))^(2:ℕ) := by ring
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hsc : s ≠ 0 := Flandrin.Shear.s_ne_zero hs
  calc
    (Flandrin.Shear.prefactor b s)^4 =
        z^2/(2*(Real.pi:ℂ))^4 := by
      change (z^(1/2:ℂ)/(2*(Real.pi:ℂ)))^(4:ℕ) = _
      rw [div_pow,hfour,hz]
    _ = (4*(Real.pi:ℂ)*(b:ℂ)*s)^(-2:ℤ) := by
      change ((Real.pi:ℂ)/((b:ℂ)*s))^2/(2*(Real.pi:ℂ))^4 =
        (4*(Real.pi:ℂ)*(b:ℂ)*s)^(Int.negSucc 1)
      rw [zpow_negSucc]
      field_simp [hπ,hbc,hsc]
      ring

theorem shear_exponent_sum_dot (b : ℝ) (s : ℂ) (t : ℝ)
    (x y : Fin 4 → ℝ) :
    (∑ i : Fin 4, (-coeffA b s t*(x i:ℂ)^2 -
      coeffB b s t*(y i:ℂ)^2 + coeffC b s t*(x i:ℂ)*(y i:ℂ))) =
      exponent b s t x y := by
  unfold exponent squareNorm scalarProd
  push_cast
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

/-- The literal, pointwise kernel identification at four Cartesian
coordinates, without a nonzero determinant guard or any additional
weight beyond what appears in the two original kernel definitions. -/
theorem shearTensor4_gaussianKernel_dot {b : ℝ} {s : ℂ}
    (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (x y : Fin 4 → ℝ) :
    Flandrin.ShearSchur.tensor 4 (Flandrin.Shear.kernel b s t) x y =
      gaussianKernel b s t x y := by
  calc
    Flandrin.ShearSchur.tensor 4 (Flandrin.Shear.kernel b s t) x y =
        (∏ _i : Fin 4, Flandrin.Shear.prefactor b s) *
          Complex.exp (∑ i : Fin 4, (-coeffA b s t*(x i:ℂ)^2 -
            coeffB b s t*(y i:ℂ)^2 + coeffC b s t*(x i:ℂ)*(y i:ℂ))) := by
      unfold Flandrin.ShearSchur.tensor
      simp only [Flandrin.Shear.kernel_exp,shear_coeffA_dot,shear_coeffB_dot,
        shear_coeffC_dot]
      rw [Finset.prod_mul_distrib,Complex.exp_sum]
    _ = gaussianKernel b s t x y := by
      unfold gaussianKernel
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        shear_prefactor_fourth_dot hb hs,shear_exponent_sum_dot]

#print axioms shear_coeffA_dot
#print axioms shear_coeffB_dot
#print axioms shear_coeffC_dot
#print axioms shear_prefactor_fourth_dot
#print axioms shear_exponent_sum_dot
#print axioms shearTensor4_gaussianKernel_dot

end Wigner.Opposing.Tube
