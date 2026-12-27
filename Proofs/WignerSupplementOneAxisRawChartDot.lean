module
public import WignerSupplementOneAxisLineAlgebraDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! # Weighted trace-free raw chart, with the time character included

The four weighted coordinates are (ξ,u,w,z).  The time coordinate
is ηξ; the trace-free matrix has weights η,η²,η³,η³.  All formulas
below use σ,k,η polynomially, without division by the degeneration
parameters.  The exact group product is in the following module. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

abbrev LineRawPoint := Fin 4 → ℝ

def lineComm (e : ℝ) : M := WignerPaperISteinStreet.bracket (B e) (A e)

theorem lineComm_entries_dot (e : ℝ) :
    lineComm e=!![0,-2*e*b e; -2*e,0] := by
  unfold lineComm WignerPaperISteinStreet.bracket
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;> ring

def lineBasisX (e σ η : ℝ) : M := (2*σ*η) • B e
def lineBasisY (e σ k η : ℝ) : M :=
  (2*σ*k*η^2) • (A e-(2*lineC e) • B e)
def lineBasisW (e σ η : ℝ) : M := (-2*σ^2*η^3) • B e
def lineBasisZ (e σ k η : ℝ) : M := (4*σ^2*k*η^3) • lineComm e

def lineV (e σ k η : ℝ) (r : LineRawPoint) : M :=
  r 0 • lineBasisX e σ η+r 1 • lineBasisY e σ k η+
    r 2 • lineBasisW e σ η+r 3 • lineBasisZ e σ k η

def lineH (e σ k η : ℝ) (r : LineRawPoint) : M :=
  (2*r 0) • B e + (2*k*η*r 1) • (A e-(2*lineC e) • B e)+
    (-2*σ*η^2*r 2) • B e+(4*σ*k*η^2*r 3) • lineComm e

def lineTrace (T : M) : ℝ := T 0 0+T 1 1

theorem lineV_factor_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineV e σ k η r=(σ*η) • lineH e σ k η r := by
  unfold lineV lineH lineBasisX lineBasisY lineBasisW lineBasisZ
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem lineH_trace_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineTrace (lineH e σ k η r)=0 := by
  unfold lineTrace lineH
  rw [A_entries,B_entries,lineComm_entries_dot]
  norm_num [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,b] <;> ring

theorem lineV_trace_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineTrace (lineV e σ k η r)=0 := by
  rw [lineV_factor_dot]
  have h := lineH_trace_dot e σ k η r
  unfold lineTrace at h ⊢
  simp only [Matrix.smul_apply,smul_eq_mul,←mul_add,h,mul_zero]

theorem lineV_det_dot (e σ k η : ℝ) (r : LineRawPoint) :
    (lineV e σ k η r).det=(σ*η)^2*(lineH e σ k η r).det := by
  rw [lineV_factor_dot,Matrix.det_smul]
  norm_num

/-- The six actual weighted commutator identities. They remain
polynomial, even as σ, k, η approach zero. -/
theorem lineBracket_XY_dot (e σ k η : ℝ) :
    bracket (lineBasisX e σ η) (lineBasisY e σ k η)=lineBasisZ e σ k η := by
  unfold bracket lineBasisX lineBasisY lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

theorem lineBracket_XW_dot (e σ η : ℝ) :
    bracket (lineBasisX e σ η) (lineBasisW e σ η)=0 := by
  unfold bracket lineBasisX lineBasisW
  rw [B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;> ring

theorem lineBracket_XZ_dot (e σ k η : ℝ) :
    bracket (lineBasisX e σ η) (lineBasisZ e σ k η)=
      (-16*σ^2*η^2) • lineBasisY e σ k η+
      (16*lineC e*σ*k*η) • lineBasisW e σ η := by
  unfold bracket lineBasisX lineBasisZ lineBasisY lineBasisW
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

theorem lineBracket_YW_dot (e σ k η : ℝ) :
    bracket (lineBasisY e σ k η) (lineBasisW e σ η)=
      (σ*η^2) • lineBasisZ e σ k η := by
  unfold bracket lineBasisY lineBasisW lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

theorem lineBracket_YZ_dot (e σ k η : ℝ) :
    bracket (lineBasisY e σ k η) (lineBasisZ e σ k η)=
      (16*lineC e*σ^2*k*η^3) • lineBasisY e σ k η+
      (-16*σ*k^2*η^2) • lineBasisW e σ η := by
  unfold bracket lineBasisY lineBasisZ lineBasisW
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

theorem lineBracket_WZ_dot (e σ k η : ℝ) :
    bracket (lineBasisW e σ η) (lineBasisZ e σ k η)=
      (16*σ^3*η^4) • lineBasisY e σ k η+
      (-16*lineC e*σ^2*k*η^3) • lineBasisW e σ η := by
  unfold bracket lineBasisW lineBasisZ lineBasisY
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

def linePair (r s : LineRawPoint) (i j : Fin 4) : ℝ := r i*s j-r j*s i

def lineWeightedBracket (e σ k η : ℝ) (r s : LineRawPoint) : LineRawPoint :=
  ![0,
    -16*σ^2*η^2*linePair r s 0 3+
      16*lineC e*σ^2*k*η^3*linePair r s 1 3+
      16*σ^3*η^4*linePair r s 2 3,
    16*lineC e*σ*k*η*linePair r s 0 3-
      16*σ*k^2*η^2*linePair r s 1 3-
      16*lineC e*σ^2*k*η^3*linePair r s 2 3,
    linePair r s 0 1+σ*η^2*linePair r s 1 2]

/-- Exact bracket on the weighted chart for arbitrary real parameters. -/
theorem lineWeightedBracket_exact_dot (e σ k η : ℝ) (r s : LineRawPoint) :
    bracket (lineV e σ k η r) (lineV e σ k η s)=
      lineV e σ k η (lineWeightedBracket e σ k η r s) := by
  unfold bracket lineV lineWeightedBracket linePair
    lineBasisX lineBasisY lineBasisW lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,lineC_eq_dot,b] <;> ring

/-- The scalar part chosen by the determinant-one positive branch. -/
def lineRawA (e σ k η : ℝ) (r : LineRawPoint) : ℝ :=
  Real.sqrt (1-(σ*η)^2*(lineH e σ k η r).det)

def lineRawChart (e σ k η : ℝ) (r : LineRawPoint) : M × ℝ :=
  (lineRawA e σ k η r • (1:M)+lineV e σ k η r,η*r 0)

/-- Rationalized scalar shift: this is the crucial boundary cancellation
which removes the apparent division by σ·η² from the raw group law. -/
theorem lineRawA_sub_one_dot (e σ k η : ℝ) (r : LineRawPoint)
    (h : 0≤1-(σ*η)^2*(lineH e σ k η r).det) :
    lineRawA e σ k η r-1=
      -(σ*η)^2*(lineH e σ k η r).det/(1+lineRawA e σ k η r) := by
  have hs := Real.sq_sqrt h
  change (lineRawA e σ k η r)^2=1-(σ*η)^2*(lineH e σ k η r).det at hs
  have ha : 0≤lineRawA e σ k η r := Real.sqrt_nonneg _
  apply (eq_div_iff (by positivity : (1+lineRawA e σ k η r)≠0)).mpr
  nlinarith only [hs]

/-- Basic trace-free 2×2 determinant and multiplication identities. -/
theorem lineTrace_det_add_scalar_dot (v : M) (h : lineTrace v=0) (a : ℝ) :
    (a • (1:M)+v).det=a^2+v.det := by
  unfold lineTrace at h
  have h' := congrArg (fun t : ℝ => a*t) h
  simp only [mul_zero] at h'
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  norm_num
  nlinarith only [h']

theorem lineTrace_mul_decompose_dot (v w : M)
    (hv : lineTrace v=0) (hw : lineTrace w=0) :
    v*w=(lineTrace (v*w)/2) • (1:M)+(1/2:ℝ) • bracket v w := by
  have hv' : v 1 1= -v 0 0 := by unfold lineTrace at hv; linarith
  have hw' : w 1 1= -w 0 0 := by unfold lineTrace at hw; linarith
  unfold lineTrace bracket
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,hv',hw'] <;> ring

theorem lineRawChart_det_dot (e σ k η : ℝ) (r : LineRawPoint)
    (h : 0≤1-(σ*η)^2*(lineH e σ k η r).det) :
    (lineRawChart e σ k η r).1.det=1 := by
  change (lineRawA e σ k η r • (1:M)+lineV e σ k η r).det=1
  rw [lineTrace_det_add_scalar_dot _ (lineV_trace_dot e σ k η r),
    lineV_det_dot,lineRawA,Real.sq_sqrt h]
  ring

#print axioms lineComm_entries_dot
#print axioms lineV_factor_dot
#print axioms lineH_trace_dot
#print axioms lineV_trace_dot
#print axioms lineV_det_dot
#print axioms lineBracket_XY_dot
#print axioms lineBracket_XW_dot
#print axioms lineBracket_XZ_dot
#print axioms lineBracket_YW_dot
#print axioms lineBracket_YZ_dot
#print axioms lineBracket_WZ_dot
#print axioms lineWeightedBracket_exact_dot
#print axioms lineRawA_sub_one_dot
#print axioms lineTrace_det_add_scalar_dot
#print axioms lineTrace_mul_decompose_dot
#print axioms lineRawChart_det_dot
end Wigner.SupplementLine
end
