module
public import WignerSupplementOneAxisChartInjectiveDot
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! # The alternating fourfold word

Two copies of μ*μ* have four independent parameters.  All actual
matrix word equalities retain the normalized chart guards.
At η=0 the word is an explicit polynomial on Heisenberg×ℝ.
Its Jacobian has a nonzero homogeneous degree-five determinant. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

def lineFourProduct (e σ k η : ℝ) (a b c d : LineRawPoint) : LineRawPoint :=
  lineCorrectProduct e σ k η
    (lineCorrectProduct e σ k η (lineCorrectProduct e σ k η a b) c) d

def lineGoodPair (e σ k η : ℝ) (r s : LineRawPoint) : Prop :=
  0≤1-(σ*η)^2*(lineH e σ k η (lineUncorrect σ r)).det ∧
  0≤1-(σ*η)^2*(lineH e σ k η (lineUncorrect σ s)).det ∧
  0≤lineRawProductScalar e σ k η (lineUncorrect σ r) (lineUncorrect σ s)

theorem lineGoodPair_product_dot {e σ k η : ℝ} {r s : LineRawPoint}
    (hσ : lineCubicScale σ≠0) (h : lineGoodPair e σ k η r s) :
    lineCorrectChart e σ k η (lineCorrectProduct e σ k η r s)=
      ((lineCorrectChart e σ k η r).1*(lineCorrectChart e σ k η s).1,
        (lineCorrectChart e σ k η r).2+(lineCorrectChart e σ k η s).2) :=
  lineCorrectChart_product_dot e σ k η r s hσ h.1 h.2.1 h.2.2

theorem lineFourProduct_chart_dot (e σ k η : ℝ) (a b c d : LineRawPoint)
    (hσ : lineCubicScale σ≠0)
    (h₁ : lineGoodPair e σ k η a b)
    (h₂ : lineGoodPair e σ k η (lineCorrectProduct e σ k η a b) c)
    (h₃ : lineGoodPair e σ k η
      (lineCorrectProduct e σ k η (lineCorrectProduct e σ k η a b) c) d) :
    lineCorrectChart e σ k η (lineFourProduct e σ k η a b c d)=
      ((lineCorrectChart e σ k η a).1*(lineCorrectChart e σ k η b).1*
        (lineCorrectChart e σ k η c).1*(lineCorrectChart e σ k η d).1,
        (lineCorrectChart e σ k η a).2+(lineCorrectChart e σ k η b).2+
        (lineCorrectChart e σ k η c).2+(lineCorrectChart e σ k η d).2) := by
  unfold lineFourProduct
  rw [lineGoodPair_product_dot hσ h₃,lineGoodPair_product_dot hσ h₂,
    lineGoodPair_product_dot hσ h₁]

def linePlusWord (e σ k η : ℝ) (t : LineRawPoint) : LineRawPoint :=
  lineFourProduct e σ k η (lineCorrectCurve e σ k η (t 0))
    (-lineCorrectCurve e σ k η (t 1)) (lineCorrectCurve e σ k η (t 2))
    (-lineCorrectCurve e σ k η (t 3))

def lineMinusWord (e σ k η : ℝ) (t : LineRawPoint) : LineRawPoint :=
  lineFourProduct e σ k η (-lineCorrectCurve e σ k η (t 0))
    (lineCorrectCurve e σ k η (t 1)) (-lineCorrectCurve e σ k η (t 2))
    (lineCorrectCurve e σ k η (t 3))

def lineLimitPlusWord (t : LineRawPoint) : LineRawPoint :=
  lineLimitProduct (lineLimitProduct
    (lineLimitProduct (lineLimitCurve (t 0)) (-lineLimitCurve (t 1)))
      (lineLimitCurve (t 2))) (-lineLimitCurve (t 3))

def lineLimitMinusWord (t : LineRawPoint) : LineRawPoint :=
  lineLimitProduct (lineLimitProduct
    (lineLimitProduct (-lineLimitCurve (t 0)) (lineLimitCurve (t 1)))
      (-lineLimitCurve (t 2))) (lineLimitCurve (t 3))

theorem linePlusWord_eta_zero_dot (e σ k : ℝ) (h : lineCubicScale σ≠0)
    (t : LineRawPoint) : linePlusWord e σ k 0 t=lineLimitPlusWord t := by
  simp only [linePlusWord,lineFourProduct,lineCorrectProduct_eta_zero_dot _ _ _ h,
    lineCorrectCurve_eta_zero_dot _ _ _ _ h,lineLimitPlusWord]

theorem lineMinusWord_eta_zero_dot (e σ k : ℝ) (h : lineCubicScale σ≠0)
    (t : LineRawPoint) : lineMinusWord e σ k 0 t=lineLimitMinusWord t := by
  simp only [lineMinusWord,lineFourProduct,lineCorrectProduct_eta_zero_dot _ _ _ h,
    lineCorrectCurve_eta_zero_dot _ _ _ _ h,lineLimitMinusWord]

def lineLimitZPolynomial (t : LineRawPoint) : ℝ :=
  (-(t 0*(t 1)^2-(t 0)^2*t 1)+(t 0*(t 2)^2-(t 0)^2*t 2)-
    (t 0*(t 3)^2-(t 0)^2*t 3)-(t 1*(t 2)^2-(t 1)^2*t 2)+
    (t 1*(t 3)^2-(t 1)^2*t 3)-(t 2*(t 3)^2-(t 2)^2*t 3))/2

def lineLimitWordPolynomial (t : LineRawPoint) : LineRawPoint :=
  ![t 0-t 1+t 2-t 3,(t 0)^2-(t 1)^2+(t 2)^2-(t 3)^2,
    (t 0)^3-(t 1)^3+(t 2)^3-(t 3)^3,lineLimitZPolynomial t]

theorem lineLimitPlusWord_poly_dot (t : LineRawPoint) :
    lineLimitPlusWord t=lineLimitWordPolynomial t := by
  funext i
  fin_cases i <;>
    simp [lineLimitPlusWord,lineLimitProduct,lineLimitCurve,
      lineLimitWordPolynomial,lineLimitZPolynomial] <;> ring

def lineReverseCoordinates (r : LineRawPoint) : LineRawPoint :=
  ![-r 0,-r 1,-r 2,r 3]

theorem lineLimitMinusWord_poly_dot (t : LineRawPoint) :
    lineLimitMinusWord t=lineReverseCoordinates (lineLimitWordPolynomial t) := by
  funext i
  fin_cases i <;>
    simp [lineLimitMinusWord,lineLimitProduct,lineLimitCurve,lineReverseCoordinates,
      lineLimitWordPolynomial,lineLimitZPolynomial] <;> ring

/-- Last-row entries in the explicit Jacobian of the limiting word. -/
def lineLimitZRow (t : LineRawPoint) : LineRawPoint :=
  ![(-(t 1)^2+2*t 0*t 1+(t 2)^2-2*t 0*t 2-(t 3)^2+2*t 0*t 3)/2,
    (-2*t 0*t 1+(t 0)^2-(t 2)^2+2*t 1*t 2+(t 3)^2-2*t 1*t 3)/2,
    (2*t 0*t 2-(t 0)^2-2*t 1*t 2+(t 1)^2-(t 3)^2+2*t 2*t 3)/2,
    (-2*t 0*t 3+(t 0)^2+2*t 1*t 3-(t 1)^2-2*t 2*t 3+(t 2)^2)/2]

def lineLimitJacobian (t : LineRawPoint) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,-1,1,-1;
    2*t 0,-2*t 1,2*t 2,-2*t 3;
    3*(t 0)^2,-3*(t 1)^2,3*(t 2)^2,-3*(t 3)^2;
    lineLimitZRow t 0,lineLimitZRow t 1,lineLimitZRow t 2,lineLimitZRow t 3]

def lineFiniteTypeDirection : LineRawPoint := ![1/2,1,5/4,2]

/-- Nonzero determinant of the actual fourfold limiting polynomial.
This is not an empirical rank calculation. -/
theorem lineLimitJacobian_nonzero_dot :
    (lineLimitJacobian lineFiniteTypeDirection).det=-(9/256:ℝ) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    lineLimitJacobian,lineLimitZRow,lineFiniteTypeDirection,Fin.succAbove] <;> ring

#print axioms lineGoodPair_product_dot
#print axioms lineFourProduct_chart_dot
#print axioms linePlusWord_eta_zero_dot
#print axioms lineMinusWord_eta_zero_dot
#print axioms lineLimitPlusWord_poly_dot
#print axioms lineLimitMinusWord_poly_dot
#print axioms lineLimitJacobian_nonzero_dot
end Wigner.SupplementLine
end
