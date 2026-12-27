module
public import WignerSupplementOneAxisRawChartDot

@[expose] public section

/-! # Exact raw group multiplication and corrected cubic coordinate

All normalization divisions in the product have been removed by
rationalizing the positive square root.  The apparent σ·η² denominator
becomes the bounded explicit lineRawCorrection.  This is the literal
matrix/time product, not a BCH approximation. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

def lineRawCorrection (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  σ*((lineH e σ k η r).det*s 0/(1+lineRawA e σ k η r)+
    (lineH e σ k η s).det*r 0/(1+lineRawA e σ k η s))

def lineRawProduct (e σ k η : ℝ) (r s : LineRawPoint) : LineRawPoint :=
  ![r 0+s 0,
    lineRawA e σ k η s*r 1+lineRawA e σ k η r*s 1+
      (1/2)*lineWeightedBracket e σ k η r s 1,
    lineRawA e σ k η s*r 2+lineRawA e σ k η r*s 2+
      (1/2)*lineWeightedBracket e σ k η r s 2+lineRawCorrection e σ k η r s,
    lineRawA e σ k η s*r 3+lineRawA e σ k η r*s 3+
      (1/2)*lineWeightedBracket e σ k η r s 3]

theorem lineRawCorrection_scalar_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η r).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η s).det) :
    (-2*σ^2*η^3)*lineRawCorrection e σ k η r s =
      (2*σ*η)*((lineRawA e σ k η r-1)*s 0+
        (lineRawA e σ k η s-1)*r 0) := by
  rw [lineRawA_sub_one_dot e σ k η r hr,lineRawA_sub_one_dot e σ k η s hs]
  unfold lineRawCorrection
  simp only [div_eq_mul_inv]
  ring

theorem lineRawCorrection_basis_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η r).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η s).det) :
    lineRawCorrection e σ k η r s • lineBasisW e σ η =
      ((lineRawA e σ k η r-1)*s 0+(lineRawA e σ k η s-1)*r 0) •
        lineBasisX e σ η := by
  unfold lineBasisW lineBasisX
  rw [smul_smul,smul_smul]
  congr 1
  calc
    _=(-2*σ^2*η^3)*lineRawCorrection e σ k η r s := by ring
    _=(2*σ*η)*((lineRawA e σ k η r-1)*s 0+
        (lineRawA e σ k η s-1)*r 0) := lineRawCorrection_scalar_dot e σ k η r s hr hs
    _=_ := by ring

theorem lineRawProduct_tracefree_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η r).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η s).det) :
    lineV e σ k η (lineRawProduct e σ k η r s)=
      lineRawA e σ k η r • lineV e σ k η s+
      lineRawA e σ k η s • lineV e σ k η r+
      (1/2:ℝ) • bracket (lineV e σ k η r) (lineV e σ k η s) := by
  rw [lineWeightedBracket_exact_dot]
  let a := lineRawA e σ k η r
  let b := lineRawA e σ k η s
  let K := lineWeightedBracket e σ k η r s
  let X := lineBasisX e σ η
  let Y := lineBasisY e σ k η
  let W := lineBasisW e σ η
  let Z := lineBasisZ e σ k η
  let f := lineRawCorrection e σ k η r s
  change (r 0+s 0) • X+
    (b*r 1+a*s 1+(1/2)*K 1) • Y+
    (b*r 2+a*s 2+(1/2)*K 2+f) • W+
    (b*r 3+a*s 3+(1/2)*K 3) • Z =
      a • (s 0 • X+s 1 • Y+s 2 • W+s 3 • Z)+
      b • (r 0 • X+r 1 • Y+r 2 • W+r 3 • Z)+
      (1/2:ℝ) • (K 0 • X+K 1 • Y+K 2 • W+K 3 • Z)
  have hK : K 0=0 := rfl
  have hf : f • W=((a-1)*s 0+(b-1)*r 0) • X :=
    lineRawCorrection_basis_dot e σ k η r s hr hs
  rw [hK,zero_smul,zero_add]
  simp only [add_smul]
  rw [hf]
  module

def lineRawProductScalar (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  lineRawA e σ k η r*lineRawA e σ k η s+
    lineTrace (lineV e σ k η r*lineV e σ k η s)/2

theorem lineRawProduct_matrix_expansion_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η r).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η s).det) :
    (lineRawChart e σ k η r).1*(lineRawChart e σ k η s).1=
      lineRawProductScalar e σ k η r s • (1:M)+
      lineV e σ k η (lineRawProduct e σ k η r s) := by
  let a := lineRawA e σ k η r
  let b := lineRawA e σ k η s
  let v := lineV e σ k η r
  let w := lineV e σ k η s
  change (a • (1:M)+v)*(b • (1:M)+w)=
    (a*b+lineTrace (v*w)/2) • (1:M)+lineV e σ k η (lineRawProduct e σ k η r s)
  rw [lineRawProduct_tracefree_dot e σ k η r s hr hs]
  change _=(a*b+lineTrace (v*w)/2) • (1:M)+
    (a • w+b • v+(1/2:ℝ) • bracket v w)
  simp only [add_mul,mul_add,smul_mul_smul,one_mul,smul_mul_assoc,mul_smul_comm,mul_one]
  conv_lhs => rw [lineTrace_mul_decompose_dot v w (lineV_trace_dot e σ k η r) (lineV_trace_dot e σ k η s)]
  module

/-- Literal normalized product, whenever the product lies in the
positive-trace chart.  The positivity is derived on the uniform
compact normalization domain in the next analytic module. -/
theorem lineRawChart_product_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η r).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η s).det)
    (hp : 0≤lineRawProductScalar e σ k η r s) :
    lineRawChart e σ k η (lineRawProduct e σ k η r s)=
      ((lineRawChart e σ k η r).1*(lineRawChart e σ k η s).1,
        (lineRawChart e σ k η r).2+(lineRawChart e σ k η s).2) := by
  let t := lineRawProduct e σ k η r s
  let c := lineRawProductScalar e σ k η r s
  have hmul := lineRawProduct_matrix_expansion_dot e σ k η r s hr hs
  have hd : (c • (1:M)+lineV e σ k η t).det=1 := by
    change (lineRawProductScalar e σ k η r s • (1:M)+
      lineV e σ k η (lineRawProduct e σ k η r s)).det=1
    rw [←hmul,Matrix.det_mul,lineRawChart_det_dot e σ k η r hr,
      lineRawChart_det_dot e σ k η s hs,one_mul]
  rw [lineTrace_det_add_scalar_dot _ (lineV_trace_dot e σ k η t),lineV_det_dot] at hd
  have ht : 1-(σ*η)^2*(lineH e σ k η t).det=c^2 := by linarith
  have ha : lineRawA e σ k η t=c := by
    rw [lineRawA,ht,Real.sqrt_sq hp]
  apply Prod.ext
  · change lineRawA e σ k η t • (1:M)+lineV e σ k η t=_
    rw [ha]
    exact hmul.symm
  · change η*(r 0+s 0)=η*r 0+η*s 0
    ring

/-! The cubic change removes the residual central coboundary.
The denominator is bounded below by 1/3 for 0≤σ≤1. -/
def lineCubicScale (σ : ℝ) : ℝ := 1-2*σ/3

def lineUncorrect (σ : ℝ) (r : LineRawPoint) : LineRawPoint :=
  ![r 0,r 1,lineCubicScale σ*r 2+(2*σ/3)*(r 0)^3,r 3]

def lineCorrect (σ : ℝ) (r : LineRawPoint) : LineRawPoint :=
  ![r 0,r 1,(r 2-(2*σ/3)*(r 0)^3)/lineCubicScale σ,r 3]

theorem lineCubicScale_lower_dot {σ : ℝ} (hσ : σ≤1) :
    (1/3:ℝ)≤lineCubicScale σ := by unfold lineCubicScale; linarith

theorem lineCorrect_uncorrect_dot {σ : ℝ} (h : lineCubicScale σ≠0) (r : LineRawPoint) :
    lineCorrect σ (lineUncorrect σ r)=r := by
  funext i
  fin_cases i <;> simp [lineCorrect,lineUncorrect,h]

theorem lineUncorrect_correct_dot {σ : ℝ} (h : lineCubicScale σ≠0) (r : LineRawPoint) :
    lineUncorrect σ (lineCorrect σ r)=r := by
  funext i
  fin_cases i <;> simp [lineCorrect,lineUncorrect,h,div_eq_mul_inv,mul_assoc] <;>
    field_simp [h] <;> ring

def lineCorrectChart (e σ k η : ℝ) (r : LineRawPoint) : M × ℝ :=
  lineRawChart e σ k η (lineUncorrect σ r)

def lineCorrectProduct (e σ k η : ℝ) (r s : LineRawPoint) : LineRawPoint :=
  lineCorrect σ (lineRawProduct e σ k η (lineUncorrect σ r) (lineUncorrect σ s))

/-- Exact degree-(1,2,3,3) Heisenberg×ℝ limiting group law. -/
def lineLimitProduct (r s : LineRawPoint) : LineRawPoint :=
  ![r 0+s 0,r 1+s 1,r 2+s 2,
    r 3+s 3+(r 0*s 1-r 1*s 0)/2]

theorem lineH_eta_zero_det_dot (e σ k : ℝ) (r : LineRawPoint) :
    (lineH e σ k 0 r).det=4*(r 0)^2 := by
  unfold lineH
  norm_num [B_entries,Matrix.det_fin_two,b] <;> ring

theorem lineRawProduct_eta_zero_dot (e σ k : ℝ) (r s : LineRawPoint) :
    lineRawProduct e σ k 0 r s=
      ![r 0+s 0,r 1+s 1,
        r 2+s 2+2*σ*((r 0)^2*s 0+r 0*(s 0)^2),
        r 3+s 3+(r 0*s 1-r 1*s 0)/2] := by
  funext i
  fin_cases i <;>
    norm_num [lineRawProduct,lineRawA,lineWeightedBracket,linePair,
      lineRawCorrection,lineH_eta_zero_det_dot] <;> ring

theorem lineCorrectProduct_eta_zero_dot (e σ k : ℝ) (hσ : lineCubicScale σ≠0)
    (r s : LineRawPoint) :
    lineCorrectProduct e σ k 0 r s=lineLimitProduct r s := by
  unfold lineCorrectProduct
  rw [lineRawProduct_eta_zero_dot]
  funext i
  fin_cases i <;>
    simp [lineCorrect,lineUncorrect,lineLimitProduct]
  field_simp [hσ]
  unfold lineCubicScale
  ring

#print axioms lineRawCorrection_scalar_dot
#print axioms lineRawCorrection_basis_dot
#print axioms lineRawProduct_tracefree_dot
#print axioms lineRawProduct_matrix_expansion_dot
#print axioms lineRawChart_product_dot
#print axioms lineCubicScale_lower_dot
#print axioms lineCorrect_uncorrect_dot
#print axioms lineUncorrect_correct_dot
#print axioms lineH_eta_zero_det_dot
#print axioms lineRawProduct_eta_zero_dot
#print axioms lineCorrectProduct_eta_zero_dot
end Wigner.SupplementLine
end
