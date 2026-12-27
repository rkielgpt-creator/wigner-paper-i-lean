module
public import WignerSupplementOneAxisWordGuardDot
public import SupplementGraphLineAnalytic
public import SupplementGraphLineConclusion

@[expose] public section

/-! # Literal author modeLift connection

The one-mode algebra uses dimensionless x,y. Restore exactly 2π
in both coordinates and undo the constant conjugation. The time
coordinate of the scalar translation is the ORIGINAL physical
frequency variable, so it is divided by the same 2π. The author
already owns the higher-dimensional projection and line-odd join. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
open Flandrin.InverseCutoff
open scoped Matrix Matrix.Norms.Operator Real

theorem lineGenerator_repeat_dot (d : ℕ) (e x y : ℝ) :
    modeRepeat d (lineMixedGenerator e (2*Real.pi*x) (2*Real.pi*y)) =
      paperJ d*mix (shearAxis d e) (shearAxis d (-e)) x y := by
  unfold lineMixedGenerator A B
  simp only [modeRepeat_add,modeRepeat_smul,modeRepeat_mul,modeRepeat_J,
    modeRepeat_P,modeRepeat_Q,shearAxis_gram,mix,mul_add,mul_smul_comm,smul_smul]
  rw [mul_comm x (2*Real.pi),mul_comm y (2*Real.pi)]

theorem lineModeCayley_repeat_dot (d : ℕ) (e x y : ℝ)
    (hD : lineMixedDen e (2*Real.pi*x) (2*Real.pi*y)≠0)
    (hg : good (shearAxis d e) (shearAxis d (-e)) y x) :
    coeffC (shearAxis d e) (shearAxis d (-e)) x y =
      modeRepeat d (lineMixedCayley e (2*Real.pi*x) (2*Real.pi*y)) := by
  let H := paperJ d*mix (shearAxis d e) (shearAxis d (-e)) x y
  have hG : modeRepeat d (lineMixedGenerator e (2*Real.pi*x) (2*Real.pi*y))=H :=
    lineGenerator_repeat_dot d e x y
  have hc := congrArg (modeRepeat d) (lineMixedCayley_left_dot e _ _ hD)
  rw [modeRepeat_mul,modeRepeat_sub,modeRepeat_add,modeRepeat_one,hG] at hc
  change IsUnit ((1:Mat d)-H).det at hg
  change ((1:Mat d)-H)⁻¹*((1:Mat d)+H)=_
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hg).mul_left_cancel
  rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hg,Matrix.one_mul,hc]

theorem lineMixedCayley_axis_dot (e x : ℝ) :
    lineMixedCayley e x 0=cx e x := by
  unfold lineMixedCayley lineMixedDen lineMixedGenerator cx u v den
  simp [smul_smul,show (2:ℝ)-(1+x^2)=1-x^2 by ring,div_mul_eq_mul_div]

theorem lineModeLift_relative_dot (e : ℝ) (u : ℝ × ℝ) (y : ℝ)
    (hu : u≠0) (ha : u.1≠0)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det)
    (hD : lineMixedDen e (2*Real.pi*(u.2/u.1)) (2*Real.pi*y)≠0) :
    modeLift e u y=lineRelative e (2*Real.pi*(u.2/u.1)) (2*Real.pi*y) := by
  let x := u.2/u.1
  let X := 2*Real.pi*x
  let Y := 2*Real.pi*y
  let P₁ := shearAxis 1 e
  let Q₁ := shearAxis 1 (-e)
  have hp := shearAxis_positive 1 e
  have hg : good P₁ Q₁ y x := (denominator_good ha).mp hi
  have hg0 : good P₁ Q₁ 0 x :=
    (denominator_good ha).mp (denominator_axis hp Q₁ hu)
  have hD0 : lineMixedDen e X (2*Real.pi*0)≠0 := by
    unfold lineMixedDen
    simp
    positivity
  have hc := lineModeCayley_repeat_dot 1 e x y hD hg
  have hc0 := lineModeCayley_repeat_dot 1 e x 0 hD0 hg0
  change coeffC P₁ Q₁ x 0=modeRepeat 1 (lineMixedCayley e X (2*Real.pi*0)) at hc0
  rw [mul_zero,lineMixedCayley_axis_dot] at hc0
  have hInv : (modeRepeat 1 (cx e X))⁻¹=modeRepeat 1 (cx e (-X)) := by
    apply Matrix.inv_eq_right_inv
    rw [←modeRepeat_mul,cx_inv,modeRepeat_one]
  unfold modeLift
  rw [stripCurve_eq hp hu ha hi]
  change singleMode (relativeAxis P₁ Q₁ x y)=lineRelative e X Y
  rw [relativeAxis,hc0,hInv,hc,←modeRepeat_mul,singleMode_repeat]
  rfl

theorem lineModeLift_infty_dot (e : ℝ) (u : ℝ × ℝ) (y : ℝ)
    (hu : u≠0) (ha : u.1=0)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    modeLift e u y=(1:M) := by
  have hz := denominator_axis (shearAxis_positive 1 e) (shearAxis 1 (-e)) hu
  have h0 := strip_infty ha hz
  have hy := strip_infty ha hi
  have hU : IsUnit (-(1:Mat 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp isUnit_one.neg
  unfold modeLift stripCurve
  rw [h0,hy,Matrix.nonsing_inv_mul _ hU,←modeRepeat_one 1,singleMode_repeat]

def lineUnconjugate (e X : ℝ) (p : M × ℝ) : M × ℝ :=
  (lineSinv e X*p.1*lineS e X,p.2/(2*Real.pi))

def lineModeProduct (p q : M × ℝ) : M × ℝ :=
  (p.1*q.1,p.2+q.2)

theorem lineUnconjugate_mul_dot (e X : ℝ) (p q : M × ℝ) :
    lineUnconjugate e X (lineModeProduct p q)=
      lineModeProduct (lineUnconjugate e X p) (lineUnconjugate e X q) := by
  apply Prod.ext
  · change lineSinv e X*(p.1*q.1)*lineS e X=
      (lineSinv e X*p.1*lineS e X)*(lineSinv e X*q.1*lineS e X)
    calc
      _=lineSinv e X*p.1*(lineS e X*lineSinv e X)*q.1*lineS e X := by
        simp only [lineS_inv_dot,Matrix.mul_one,Matrix.mul_assoc]
      _=_ := by simp only [Matrix.mul_assoc]
  · change (p.2+q.2)/(2*Real.pi)=p.2/(2*Real.pi)+q.2/(2*Real.pi)
    ring

theorem lineRawScalar_pos_dot (e : ℝ) {σ k y : ℝ}
    (hσ : 0≤σ) (hσ1 : σ≤1) (hk : |k|≤1/2)
    (hy : |y|≤min (1/4) (1/(2*(1+|lineC e|)))) :
    0<lineRawScalar e σ k y := by
  have hD := lineRawDen_lower_dot e hσ hk (hy.trans (min_le_right _ _))
  have hDp : 0<lineRawDen e σ k y := (by norm_num : (0:ℝ)<1/2).trans_le hD
  have hy' : |y|≤1/4 := hy.trans (min_le_left _ _)
  have hy2 : y^2≤1/16 := by
    rw [←sq_abs y]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy') (by positivity : 0≤1/4+|y|)]
  have hσ2 : σ^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hσ1) (by positivity : 0≤1+σ)]
  have hnum : 2*σ^2*y^2≤1/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hy2 (by positivity : 0≤2*σ^2),hσ2]
  unfold lineRawScalar
  apply sub_pos.mpr
  apply (div_lt_iff₀ hDp).mpr
  linarith only [hnum,hD]

/-- The actual corrected chart realizes the literal author scalar
matrix curve with its ORIGINAL time coordinate. -/
theorem lineCorrectChart_actual_mode_dot (e : ℝ) (u : ℝ × ℝ) (y η t : ℝ)
    (hu : u≠0) (ha : u.1≠0)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det)
    (ht : η*t=2*Real.pi*y)
    (hsmall : |2*Real.pi*y|≤min (1/4) (1/(2*(1+|lineC e|)))) :
    let X := 2*Real.pi*(u.2/u.1)
    lineUnconjugate e X
      (lineCorrectChart e (lineSigma X) (lineK X) η
        (lineCorrectCurve e (lineSigma X) (lineK X) η t)) =
      (modeLift e u y,y) := by
  let X := 2*Real.pi*(u.2/u.1)
  let σ := lineSigma X
  let k := lineK X
  have hσ := (lineSigma_pos_dot X).le
  have hσ1 := lineSigma_le_dot X
  have hk := lineK_abs_dot X
  have hsk := lineSigma_k_sq_dot X
  have hD := lineRawDen_lower_dot e hσ hk (hsmall.trans (min_le_right _ _))
  have hDn : lineRawDen e σ k (2*Real.pi*y)≠0 :=
    ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le hD)
  have hMixed : lineMixedDen e X (2*Real.pi*y)≠0 := by
    intro hz
    apply hDn
    change lineRawDen e (lineSigma X) (lineK X) (2*Real.pi*y)=0
    rw [lineRawDen_exact_dot,hz,zero_div]
  have hA := (lineRawScalar_pos_dot e hσ hσ1 hk hsmall).le
  have hc : lineCubicScale σ≠0 := ne_of_gt
    ((by norm_num : (0:ℝ)<1/3).trans_le (lineCubicScale_lower_dot hσ1))
  change lineUnconjugate e X
    (lineCorrectChart e σ k η (lineCorrectCurve e σ k η t))=_
  have hD' : lineRawDen e σ k (η*t)≠0 := by rw [ht]; exact hDn
  have hA' : 0≤lineRawScalar e σ k (η*t) := by rw [ht]; exact hA
  rw [lineCorrectCurveChart_eq_dot e σ k η t hsk hD' hA' hc,ht]
  have hraw := lineRelative_raw_exact_dot e X (2*Real.pi*y) hMixed
  have hmode := lineModeLift_relative_dot e u y hu ha hi hMixed
  apply Prod.ext
  · change lineSinv e X*lineRawMatrix e σ k (2*Real.pi*y)*lineS e X=modeLift e u y
    rw [hmode,←hraw]
    calc
      _=(lineSinv e X*lineS e X)*lineRelative e X (2*Real.pi*y)*
        (lineSinv e X*lineS e X) := by simp only [Matrix.mul_assoc]
      _=_ := by rw [lineSinv_S_dot,Matrix.one_mul,Matrix.mul_one]
  · change (2*Real.pi*y)/(2*Real.pi)=y
    field_simp [Real.pi_ne_zero]

#print axioms lineGenerator_repeat_dot
#print axioms lineModeCayley_repeat_dot
#print axioms lineMixedCayley_axis_dot
#print axioms lineModeLift_relative_dot
#print axioms lineModeLift_infty_dot
#print axioms lineUnconjugate_mul_dot
#print axioms lineRawScalar_pos_dot
#print axioms lineCorrectChart_actual_mode_dot
end Wigner.SupplementLine
end
