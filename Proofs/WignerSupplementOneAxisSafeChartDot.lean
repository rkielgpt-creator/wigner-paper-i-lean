module
public import WignerSupplementOneAxisFiniteTypeDot
public import SupplementGraphStripWindow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! # Globally smooth auxiliary normalized charts

The positive clamp agrees exactly with its argument above 1/4.
It is ONLY used to extend the actual compact normalized formulas
to a globally smooth auxiliary function.  Every actual word and
translation is later identified on the positive-denominator guard
before any derivative, TV or operator estimate is transported. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Set Filter Real
open scoped Matrix Matrix.Norms.Operator ContDiff Topology

@[fun_prop] theorem lineVecCons_smooth_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : E → ℝ} {g : E → Fin n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => Matrix.vecCons (f x) (g x)) := by
  rw [contDiff_pi]
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => exact (contDiff_pi.mp hg i)

def lineClamp (x : ℝ) : ℝ :=
  smoothTransition (8*x-1)*x+(1-smoothTransition (8*x-1))

theorem lineClamp_pos_dot (x : ℝ) : 0<lineClamp x := by
  let χ := smoothTransition (8*x-1)
  have hχ0 : 0≤χ := smoothTransition.nonneg _
  have hχ1 : χ≤1 := smoothTransition.le_one _
  by_cases h : x≤1/8
  · have he : χ=0 := smoothTransition.zero_of_nonpos (by linarith)
    change 0<χ*x+(1-χ)
    rw [he]
    norm_num
  · have hx : 0<x := by linarith
    have h₁ := mul_nonneg hχ0 hx.le
    have h₂ := sub_nonneg.mpr hχ1
    by_cases hc : χ=0
    · change 0<χ*x+(1-χ); rw [hc]; norm_num
    · have hp : 0<χ*x := mul_pos (lt_of_le_of_ne hχ0 (Ne.symm hc)) hx
      change 0<χ*x+(1-χ)
      linarith

theorem lineClamp_eq_dot {x : ℝ} (hx : 1/4≤x) : lineClamp x=x := by
  unfold lineClamp
  rw [smoothTransition.one_of_one_le (by linarith),one_mul,sub_self,add_zero]

@[fun_prop]
theorem lineClamp_smooth_dot : ContDiff ℝ ∞ lineClamp := by
  have hh : ContDiff ℝ ∞ (fun x : ℝ=>smoothTransition (8*x-1)) :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact (hh.mul contDiff_id).add (contDiff_const.sub hh)

def lineSafeInv (x : ℝ) : ℝ := (lineClamp x)⁻¹
def lineSafeSqrt (x : ℝ) : ℝ := Real.sqrt (lineClamp x)

theorem lineSafeInv_eq_dot {x : ℝ} (hx : 1/4≤x) : lineSafeInv x=x⁻¹ := by
  rw [lineSafeInv,lineClamp_eq_dot hx]

theorem lineSafeSqrt_eq_dot {x : ℝ} (hx : 1/4≤x) : lineSafeSqrt x=Real.sqrt x := by
  rw [lineSafeSqrt,lineClamp_eq_dot hx]

@[fun_prop]
theorem lineSafeInv_smooth_dot : ContDiff ℝ ∞ lineSafeInv :=
  lineClamp_smooth_dot.inv (fun x => (lineClamp_pos_dot x).ne')

@[fun_prop]
theorem lineSafeSqrt_smooth_dot : ContDiff ℝ ∞ lineSafeSqrt :=
  lineClamp_smooth_dot.sqrt (fun x => (lineClamp_pos_dot x).ne')

def lineRad (e σ k η : ℝ) (r : LineRawPoint) := 1-(σ*η)^2*(lineH e σ k η r).det

def lineSafeA (e σ k η : ℝ) (r : LineRawPoint) : ℝ :=
  lineSafeSqrt (lineRad e σ k η r)

def lineSafeCorrection (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  σ*((lineH e σ k η r).det*s 0*lineSafeInv (1+lineSafeA e σ k η r)+
    (lineH e σ k η s).det*r 0*lineSafeInv (1+lineSafeA e σ k η s))

def lineSafeRawProduct (e σ k η : ℝ) (r s : LineRawPoint) : LineRawPoint :=
  ![r 0+s 0,
    lineSafeA e σ k η s*r 1+lineSafeA e σ k η r*s 1+
      (1/2)*lineWeightedBracket e σ k η r s 1,
    lineSafeA e σ k η s*r 2+lineSafeA e σ k η r*s 2+
      (1/2)*lineWeightedBracket e σ k η r s 2+lineSafeCorrection e σ k η r s,
    lineSafeA e σ k η s*r 3+lineSafeA e σ k η r*s 3+
      (1/2)*lineWeightedBracket e σ k η r s 3]

def lineSafeCorrect (σ : ℝ) (r : LineRawPoint) : LineRawPoint :=
  ![r 0,r 1,(r 2-(2*σ/3)*(r 0)^3)*lineSafeInv (lineCubicScale σ),r 3]

def lineSafeProduct (e σ k η : ℝ) (r s : LineRawPoint) : LineRawPoint :=
  lineSafeCorrect σ (lineSafeRawProduct e σ k η (lineUncorrect σ r) (lineUncorrect σ s))

def lineSafeRawCurve (e σ k η t : ℝ) : LineRawPoint :=
  ![t,t^2*lineSafeInv (lineRawDen e σ k (η*t)),
      t^3*lineSafeInv (lineRawDen e σ k (η*t)),0]

def lineSafeCurve (e σ k η t : ℝ) : LineRawPoint :=
  lineSafeCorrect σ (lineSafeRawCurve e σ k η t)

theorem lineSafeA_eq_dot {e σ k η : ℝ} {r : LineRawPoint}
    (h : 1/4≤lineRad e σ k η r) :
    lineSafeA e σ k η r=lineRawA e σ k η r := by
  unfold lineSafeA lineRad lineRawA
  exact lineSafeSqrt_eq_dot h

theorem lineSafeRawProduct_eq_dot {e σ k η : ℝ} {r s : LineRawPoint}
    (hr : 1/4≤lineRad e σ k η r) (hs : 1/4≤lineRad e σ k η s) :
    lineSafeRawProduct e σ k η r s=lineRawProduct e σ k η r s := by
  have ha : lineSafeA e σ k η r=lineRawA e σ k η r := lineSafeA_eq_dot hr
  have hb : lineSafeA e σ k η s=lineRawA e σ k η s := lineSafeA_eq_dot hs
  have h₁ : 1/4≤1+lineRawA e σ k η r := by
    have h := Real.sqrt_nonneg (1-(σ*η)^2*(lineH e σ k η r).det)
    change 0≤lineRawA e σ k η r at h
    linarith
  have h₂ : 1/4≤1+lineRawA e σ k η s := by
    have h := Real.sqrt_nonneg (1-(σ*η)^2*(lineH e σ k η s).det)
    change 0≤lineRawA e σ k η s at h
    linarith
  simp only [lineSafeRawProduct,lineRawProduct,lineSafeCorrection,lineRawCorrection,
    ha,hb,lineSafeInv_eq_dot h₁,lineSafeInv_eq_dot h₂,div_eq_mul_inv]

theorem lineSafeCorrect_eq_dot {σ : ℝ} (hσ : 1/4≤lineCubicScale σ)
    (r : LineRawPoint) : lineSafeCorrect σ r=lineCorrect σ r := by
  simp only [lineSafeCorrect,lineCorrect,lineSafeInv_eq_dot hσ,div_eq_mul_inv]

theorem lineSafeProduct_eq_dot {e σ k η : ℝ} {r s : LineRawPoint}
    (hσ : 1/4≤lineCubicScale σ)
    (hr : 1/4≤lineRad e σ k η (lineUncorrect σ r))
    (hs : 1/4≤lineRad e σ k η (lineUncorrect σ s)) :
    lineSafeProduct e σ k η r s=lineCorrectProduct e σ k η r s := by
  unfold lineSafeProduct lineCorrectProduct
  rw [lineSafeRawProduct_eq_dot hr hs,lineSafeCorrect_eq_dot hσ]

theorem lineSafeCurve_eq_dot {e σ k η t : ℝ}
    (hσ : 1/4≤lineCubicScale σ) (hD : 1/4≤lineRawDen e σ k (η*t)) :
    lineSafeCurve e σ k η t=lineCorrectCurve e σ k η t := by
  unfold lineSafeCurve lineCorrectCurve
  rw [lineSafeCorrect_eq_dot hσ]
  simp only [lineSafeRawCurve,lineRawCurvePoint,lineSafeInv_eq_dot hD,div_eq_mul_inv]

/-- Global smoothness is deliberately proved for the safe functions,
rather than assuming the totalized original division is smooth. -/
abbrev LineSafeInput := ℝ × ℝ × ℝ × LineRawPoint
abbrev LineSafePairInput := ℝ × ℝ × ℝ × LineRawPoint × LineRawPoint
abbrev LineSafeCurveInput := ℝ × ℝ × ℝ × ℝ

@[fun_prop]
theorem lineSafeA_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (fun p : LineSafeInput =>
      lineSafeA e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold lineSafeA lineRad
  simp_rw [Matrix.det_fin_two,lineH]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

@[fun_prop]
theorem lineSafeRawProduct_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (fun p : LineSafePairInput =>
      lineSafeRawProduct e p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rw [contDiff_pi]
  intro i
  unfold lineSafeRawProduct lineSafeCorrection lineWeightedBracket linePair
  simp_rw [Matrix.det_fin_two,lineH]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> simp <;> fun_prop

@[fun_prop]
theorem lineUncorrect_smooth_dot :
    ContDiff ℝ ∞ (fun p : ℝ × LineRawPoint=>lineUncorrect p.1 p.2) := by
  unfold lineUncorrect lineCubicScale
  fun_prop

@[fun_prop]
theorem lineSafeCorrect_smooth_dot :
    ContDiff ℝ ∞ (fun p : ℝ × LineRawPoint=>lineSafeCorrect p.1 p.2) := by
  unfold lineSafeCorrect lineCubicScale
  fun_prop

@[fun_prop]
theorem lineSafeProduct_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (fun p : LineSafePairInput =>
      lineSafeProduct e p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold lineSafeProduct
  fun_prop

@[fun_prop]
theorem lineSafeCurve_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (fun p : LineSafeCurveInput =>
      lineSafeCurve e p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold lineSafeCurve lineSafeRawCurve lineRawDen
  fun_prop

#print axioms lineClamp_pos_dot
#print axioms lineClamp_eq_dot
#print axioms lineClamp_smooth_dot
#print axioms lineSafeInv_eq_dot
#print axioms lineSafeSqrt_eq_dot
#print axioms lineSafeInv_smooth_dot
#print axioms lineSafeSqrt_smooth_dot
#print axioms lineSafeA_eq_dot
#print axioms lineSafeRawProduct_eq_dot
#print axioms lineSafeCorrect_eq_dot
#print axioms lineSafeProduct_eq_dot
#print axioms lineSafeCurve_eq_dot
#print axioms lineSafeA_smooth_dot
#print axioms lineSafeRawProduct_smooth_dot
#print axioms lineUncorrect_smooth_dot
#print axioms lineSafeCorrect_smooth_dot
#print axioms lineSafeProduct_smooth_dot
#print axioms lineSafeCurve_smooth_dot
end Wigner.SupplementLine
end
