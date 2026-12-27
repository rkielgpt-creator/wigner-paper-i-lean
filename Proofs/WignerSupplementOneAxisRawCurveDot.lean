module
public import WignerSupplementOneAxisRawProductDot

@[expose] public section

/-! # Literal normalized curve and positive-trace chart

These identities convert the exact raw relative Cayley curve into the
corrected, weight-(1,2,3,3) coordinates.  The corrected curve at η=0
is exactly (t,t²,t³,0), including the time character coordinate.
No asymptotic replacement of the actual unitary action is made. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

def lineRawCurvePoint (e σ k η t : ℝ) : LineRawPoint :=
  ![t,t^2/lineRawDen e σ k (η*t),t^3/lineRawDen e σ k (η*t),0]

def lineCorrectCurve (e σ k η t : ℝ) : LineRawPoint :=
  lineCorrect σ (lineRawCurvePoint e σ k η t)

def lineLimitCurve (t : ℝ) : LineRawPoint := ![t,t^2,t^3,0]

theorem lineRawCurve_tracefree_dot (e σ k η t : ℝ)
    (hD : lineRawDen e σ k (η*t)≠0) :
    lineV e σ k η (lineRawCurvePoint e σ k η t)=
      lineRawTracefree e σ k (η*t) := by
  unfold lineV lineRawCurvePoint lineBasisX lineBasisY lineBasisW lineBasisZ
    lineRawTracefree
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  simp
  generalize hden : lineRawDen e σ k (η*t) = d at hD ⊢
  field_simp [hD]
  rw [← hden]
  unfold lineRawDen
  ring

theorem lineRawBase_det_dot (e k y : ℝ) :
    (B e+(k*y) • A e).det=1+2*lineC e*k*y+k^2*y^2 := by
  rw [Matrix.det_fin_two,A_entries,B_entries]
  norm_num [lineC_eq_dot,b] <;> ring

theorem lineRawTracefree_trace_dot (e σ k y : ℝ) :
    lineTrace (lineRawTracefree e σ k y)=0 := by
  unfold lineTrace lineRawTracefree
  rw [A_entries,B_entries]
  norm_num [b] <;> ring

theorem lineRawTracefree_det_dot (e σ k y : ℝ) :
    (lineRawTracefree e σ k y).det=
      (2*σ*y/lineRawDen e σ k y)^2*(1+2*lineC e*k*y+k^2*y^2) := by
  rw [lineRawTracefree,Matrix.det_smul,lineRawBase_det_dot]
  norm_num

theorem lineRawMatrix_det_dot (e σ k y : ℝ)
    (hsk : k^2+σ^2=σ) (hD : lineRawDen e σ k y≠0) :
    (lineRawMatrix e σ k y).det=1 := by
  unfold lineRawMatrix
  rw [lineTrace_det_add_scalar_dot _ (lineRawTracefree_trace_dot e σ k y),
    lineRawTracefree_det_dot,lineRawScalar]
  have he : 1+2*lineC e*k*y+k^2*y^2=lineRawDen e σ k y-σ^2*y^2 := by
    unfold lineRawDen
    have h := congrArg (fun x : ℝ => x*y^2) hsk
    nlinarith only [h]
  rw [he]
  field_simp [hD] <;> ring

/-- The actual curve is in the positive scalar matrix chart. -/
theorem lineRawCurveChart_eq_dot (e σ k η t : ℝ)
    (hsk : k^2+σ^2=σ) (hD : lineRawDen e σ k (η*t)≠0)
    (ha : 0≤lineRawScalar e σ k (η*t)) :
    lineRawChart e σ k η (lineRawCurvePoint e σ k η t)=
      (lineRawMatrix e σ k (η*t),η*t) := by
  let r := lineRawCurvePoint e σ k η t
  let v := lineRawTracefree e σ k (η*t)
  let a := lineRawScalar e σ k (η*t)
  have hv : lineV e σ k η r=v := lineRawCurve_tracefree_dot e σ k η t hD
  have hd : (a • (1:M)+v).det=1 := lineRawMatrix_det_dot e σ k (η*t) hsk hD
  have htrace : lineTrace v=0 := lineRawTracefree_trace_dot e σ k (η*t)
  rw [lineTrace_det_add_scalar_dot v htrace] at hd
  have hrad : 1-(σ*η)^2*(lineH e σ k η r).det=a^2 := by
    rw [←lineV_det_dot,hv]
    linarith
  have hA : lineRawA e σ k η r=a := by
    rw [lineRawA,hrad,Real.sqrt_sq ha]
  apply Prod.ext
  · change lineRawA e σ k η r • (1:M)+lineV e σ k η r=a • (1:M)+v
    rw [hA,hv]
  · rfl

theorem lineCorrectCurveChart_eq_dot (e σ k η t : ℝ)
    (hsk : k^2+σ^2=σ) (hD : lineRawDen e σ k (η*t)≠0)
    (ha : 0≤lineRawScalar e σ k (η*t))
    (hσ : lineCubicScale σ≠0) :
    lineCorrectChart e σ k η (lineCorrectCurve e σ k η t)=
      (lineRawMatrix e σ k (η*t),η*t) := by
  unfold lineCorrectChart lineCorrectCurve
  rw [lineUncorrect_correct_dot hσ]
  exact lineRawCurveChart_eq_dot e σ k η t hsk hD ha

theorem lineCorrectCurve_eta_zero_dot (e σ k t : ℝ)
    (hσ : lineCubicScale σ≠0) :
    lineCorrectCurve e σ k 0 t=lineLimitCurve t := by
  funext i
  fin_cases i <;>
    simp [lineCorrectCurve,lineCorrect,lineRawCurvePoint,lineRawDen,lineLimitCurve]
  field_simp [hσ]
  unfold lineCubicScale
  ring

theorem lineCorrectChart_product_dot (e σ k η : ℝ) (r s : LineRawPoint)
    (hσ : lineCubicScale σ≠0)
    (hr : 0≤1-(σ*η)^2*(lineH e σ k η (lineUncorrect σ r)).det)
    (hs : 0≤1-(σ*η)^2*(lineH e σ k η (lineUncorrect σ s)).det)
    (hp : 0≤lineRawProductScalar e σ k η (lineUncorrect σ r) (lineUncorrect σ s)) :
    lineCorrectChart e σ k η (lineCorrectProduct e σ k η r s)=
      ((lineCorrectChart e σ k η r).1*(lineCorrectChart e σ k η s).1,
        (lineCorrectChart e σ k η r).2+(lineCorrectChart e σ k η s).2) := by
  unfold lineCorrectChart lineCorrectProduct
  rw [lineUncorrect_correct_dot hσ]
  exact lineRawChart_product_dot e σ k η _ _ hr hs hp

/-! Inverse and actual chart injectivity will be used for right and
left translation in the TV estimate. -/
theorem lineV_neg_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineV e σ k η (-r)= -lineV e σ k η r := by
  simp only [lineV,Pi.neg_apply,neg_smul]
  abel

theorem lineH_neg_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineH e σ k η (-r)= -lineH e σ k η r := by
  unfold lineH
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul,Pi.neg_apply]
  ring

theorem lineRawA_neg_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineRawA e σ k η (-r)=lineRawA e σ k η r := by
  unfold lineRawA
  rw [lineH_neg_dot,Matrix.det_neg]
  norm_num

theorem lineTrace_square_dot (v : M) (h : lineTrace v=0) :
    v*v= -v.det • (1:M) := by
  have h' : v 1 1= -v 0 0 := by unfold lineTrace at h; linarith
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,h'] <;> ring

theorem lineRawChart_inverse_dot (e σ k η : ℝ) (r : LineRawPoint)
    (h : 0≤1-(σ*η)^2*(lineH e σ k η r).det) :
    (lineRawChart e σ k η r).1*(lineRawChart e σ k η (-r)).1=(1:M) ∧
    (lineRawChart e σ k η (-r)).1*(lineRawChart e σ k η r).1=(1:M) := by
  let A₀ := lineRawA e σ k η r
  let V := lineV e σ k η r
  have hv : lineTrace V=0 := lineV_trace_dot e σ k η r
  have hsq : A₀^2+V.det=1 := by
    change (lineRawA e σ k η r)^2+(lineV e σ k η r).det=1
    rw [lineRawA,Real.sq_sqrt h,lineV_det_dot]
    ring
  have hV := lineTrace_square_dot V hv
  change (A₀ • (1:M)+V)*
      (lineRawA e σ k η (-r) • (1:M)+lineV e σ k η (-r))=(1:M) ∧
    (lineRawA e σ k η (-r) • (1:M)+lineV e σ k η (-r))*(A₀ • (1:M)+V)=(1:M)
  rw [lineRawA_neg_dot,lineV_neg_dot,← sub_eq_add_neg]
  change (A₀ • (1:M)+V)*(A₀ • (1:M)-V)=(1:M) ∧
    (A₀ • (1:M)-V)*(A₀ • (1:M)+V)=(1:M)
  constructor <;>
    calc
      _=(A₀^2) • (1:M)-V*V := by
        simp only [mul_sub,sub_mul,add_mul,mul_add,smul_mul_smul,one_mul,
          smul_mul_assoc,mul_smul_comm,mul_one,pow_two,smul_add,smul_sub,smul_smul]
        abel
      _=(A₀^2+V.det) • (1:M) := by rw [hV,neg_smul,sub_neg_eq_add,add_smul]
      _=1 := by rw [hsq,one_smul]

theorem lineUncorrect_neg_dot (σ : ℝ) (r : LineRawPoint) :
    lineUncorrect σ (-r)= -lineUncorrect σ r := by
  funext i
  fin_cases i <;> simp [lineUncorrect] <;> ring

theorem lineCorrectChart_inverse_dot (e σ k η : ℝ) (r : LineRawPoint)
    (h : 0≤1-(σ*η)^2*(lineH e σ k η (lineUncorrect σ r)).det) :
    (lineCorrectChart e σ k η r).1*(lineCorrectChart e σ k η (-r)).1=(1:M) ∧
    (lineCorrectChart e σ k η (-r)).1*(lineCorrectChart e σ k η r).1=(1:M) := by
  unfold lineCorrectChart
  rw [lineUncorrect_neg_dot]
  exact lineRawChart_inverse_dot e σ k η _ h

#print axioms lineRawCurve_tracefree_dot
#print axioms lineRawBase_det_dot
#print axioms lineRawTracefree_trace_dot
#print axioms lineRawTracefree_det_dot
#print axioms lineRawMatrix_det_dot
#print axioms lineRawCurveChart_eq_dot
#print axioms lineCorrectCurveChart_eq_dot
#print axioms lineCorrectCurve_eta_zero_dot
#print axioms lineCorrectChart_product_dot
#print axioms lineV_neg_dot
#print axioms lineH_neg_dot
#print axioms lineRawA_neg_dot
#print axioms lineTrace_square_dot
#print axioms lineRawChart_inverse_dot
#print axioms lineUncorrect_neg_dot
#print axioms lineCorrectChart_inverse_dot
end Wigner.SupplementLine
end
