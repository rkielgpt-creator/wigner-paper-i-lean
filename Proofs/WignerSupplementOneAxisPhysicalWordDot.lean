module
public import WignerSupplementOneAxisMovingVelocityDot

@[expose] public section

/-! # The actual alternating physical one-mode word

All four factors and the small additional fine factor are the
author's literal modeLift, with its ORIGINAL real translation
coordinate. Matrix conjugation and time rescaling are exact group
homomorphisms. This transports the normalized test estimate
without changing the ambient Haar measure or losing central phase. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal

def lineModeInverse (g : M×ℝ) : M×ℝ := (g.1⁻¹,-g.2)

theorem lineModeProduct_assoc_dot (a b c : M×ℝ) :
    lineModeProduct (lineModeProduct a b) c=lineModeProduct a (lineModeProduct b c) := by
  ext <;> simp [lineModeProduct,mul_assoc,add_assoc]

theorem lineCorrectChart_zero_dot (e σ k η : ℝ) :
    lineCorrectChart e σ k η 0=((1:M),0) := by
  simp [lineCorrectChart,lineRawChart,lineUncorrect,lineRawA,lineV,lineH]

theorem lineCorrectChart_det_dot (e σ k η : ℝ) (r : LineRawPoint)
    (hr:0≤lineRad e σ k η (lineUncorrect σ r)) :
    (lineCorrectChart e σ k η r).1.det=1 :=
  lineRawChart_det_dot e σ k η _ hr

theorem lineCorrectChart_inverse_exact_dot (e σ k η : ℝ) (r : LineRawPoint)
    (hr:0≤lineRad e σ k η (lineUncorrect σ r)) :
    lineCorrectChart e σ k η (-r)=lineModeInverse (lineCorrectChart e σ k η r) := by
  have hd := lineCorrectChart_det_dot e σ k η r hr
  have hi := (lineCorrectChart_inverse_dot e σ k η r hr).2
  have hu : IsUnit (lineCorrectChart e σ k η r).1.det := by rw [hd];exact isUnit_one
  apply Prod.ext
  · change (lineCorrectChart e σ k η (-r)).1=(lineCorrectChart e σ k η r).1⁻¹
    calc
      _=(lineCorrectChart e σ k η (-r)).1*
        ((lineCorrectChart e σ k η r).1*(lineCorrectChart e σ k η r).1⁻¹):=by
          rw [Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
      _=_:=by rw [←Matrix.mul_assoc,hi,Matrix.one_mul]
  · simp [lineCorrectChart,lineRawChart,lineUncorrect_neg_dot,lineModeInverse]

theorem lineUnconjugate_one_dot (e X : ℝ) :
    lineUnconjugate e X ((1:M),0)=((1:M),0) := by
  simp [lineUnconjugate,lineSinv_S_dot]

theorem lineUnconjugate_inv_dot (e X : ℝ) (g : M×ℝ) (hg:g.1.det=1) :
    lineUnconjugate e X (lineModeInverse g)=lineModeInverse (lineUnconjugate e X g) := by
  have hi : IsUnit g.1.det:=by rw [hg];exact isUnit_one
  have hG : lineModeProduct g (lineModeInverse g)=((1:M),0) := by
    simp [lineModeProduct,lineModeInverse,Matrix.mul_nonsing_inv _ hi]
  have hU := congrArg (lineUnconjugate e X) hG
  rw [lineUnconjugate_mul_dot,lineUnconjugate_one_dot] at hU
  have h := congrArg Prod.fst hU
  change (lineUnconjugate e X g).1*(lineUnconjugate e X (lineModeInverse g)).1=(1:M) at h
  have hu : IsUnit (lineUnconjugate e X g).1.det :=
    by
      have hd:=congrArg Matrix.det h
      rw [Matrix.det_mul,Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd
  apply Prod.ext
  · change (lineUnconjugate e X (lineModeInverse g)).1=(lineUnconjugate e X g).1⁻¹
    calc
      _=((lineUnconjugate e X g).1⁻¹*(lineUnconjugate e X g).1)*
        (lineUnconjugate e X (lineModeInverse g)).1:=by
          rw [Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
      _=_:=by rw [Matrix.mul_assoc,h,Matrix.mul_one]
  · simp [lineModeInverse,lineUnconjugate,neg_div]

def linePhysicalFactor (e : ℝ) (u : ℝ×ℝ) (y : ℝ) (inv : Bool) : M×ℝ :=
  if inv then lineModeInverse (modeLift e u y,y) else (modeLift e u y,y)

def linePhysicalWord (e : ℝ) (u:ℝ×ℝ) (s:ℝ) (flip:Bool) (p:LineRawPoint) : M×ℝ :=
  lineModeProduct (lineModeProduct (lineModeProduct
    (linePhysicalFactor e u (s*p 0) flip)
    (linePhysicalFactor e u (s*p 1) (!flip)))
    (linePhysicalFactor e u (s*p 2) flip))
    (linePhysicalFactor e u (s*p 3) (!flip))

theorem lineRawCurve_rad_nonneg_dot (e σ k η t:ℝ)
    (hsk:k^2+σ^2=σ) (hD:lineRawDen e σ k (η*t)≠0) :
    0≤lineRad e σ k η (lineRawCurvePoint e σ k η t) := by
  let r:=lineRawCurvePoint e σ k η t
  let v:=lineRawTracefree e σ k (η*t)
  let a:=lineRawScalar e σ k (η*t)
  have hv:lineV e σ k η r=v:=lineRawCurve_tracefree_dot e σ k η t hD
  have hd:(a • (1:M)+v).det=1:=lineRawMatrix_det_dot e σ k (η*t) hsk hD
  rw [lineTrace_det_add_scalar_dot v (lineRawTracefree_trace_dot e σ k (η*t))] at hd
  change 0≤1-(σ*η)^2*(lineH e σ k η r).det
  rw [←lineV_det_dot,hv]
  linarith only [hd,sq_nonneg a]

theorem lineCorrectChart_continuous_dot (e σ k η : ℝ) :
    Continuous (lineCorrectChart e σ k η) := by
  unfold lineCorrectChart lineRawChart lineRawA lineH lineV lineUncorrect
  simp_rw [Matrix.det_fin_two]
  fun_prop

theorem lineUnconjugate_continuous_dot (e X:ℝ) : Continuous (lineUnconjugate e X) := by
  unfold lineUnconjugate
  fun_prop

theorem lineSafeCurve_zero_dot (e σ k η : ℝ) :
    lineSafeCurve e σ k η 0=0 := by
  unfold lineSafeCurve lineSafeRawCurve lineSafeCorrect
  ext i
  fin_cases i <;> simp [lineRawDen,lineSafeInv,lineClamp,lineCubicScale]

/-- Uniform norm of the coarse-chart representation of a fine
factor. It is smooth even at the compactified degeneracies. -/
theorem lineSafeCurve_small_uniform_dot (e : ℝ) :
    ∃ L : ℝ,1≤L∧∀ σ k η : ℝ,σ∈Icc (0:ℝ) 1→k∈Icc (-(1/2:ℝ)) (1/2)→
      |η|≤1→∀ t:ℝ,|t|≤1→‖lineSafeCurve e σ k η t‖≤L*|t| := by
  let K : Set LineSafeCurveInput :=
    Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let F := fun p:LineSafeCurveInput=>lineSafeCurve e p.1 p.2.1 p.2.2.1 p.2.2.2
  have hF:ContDiff ℝ ∞ F:=lineSafeCurve_smooth_dot e
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn
    (contDiff_infty_iff_fderiv.mp hF).2.continuous.continuousOn
  let L:=max 1 C
  refine ⟨L,le_max_left _ _,?_⟩
  intro σ k η hσ hk hη t ht
  let g:=lineSafeCurve e σ k η
  let D:=fun y=>fderiv ℝ F (σ,k,η,y) (0,0,0,1)
  have hd(y:ℝ):HasDerivAt g (D y) y:=
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      (((hasDerivAt_const y σ).prodMk ((hasDerivAt_const y k).prodMk
        ((hasDerivAt_const y η).prodMk (hasDerivAt_id' y)))))
  have hD(y:ℝ) (hy:|y|≤1):‖D y‖≤L:=by
    have hq:(σ,k,η,y)∈K:=⟨hσ,hk,abs_le.mp hη,abs_le.mp hy⟩
    exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp [Prod.norm_def])).trans
      ((hC _ hq).trans (le_max_right _ _))
  have hg0:g 0=0:=lineSafeCurve_zero_dot e σ k η
  by_cases ht0:0≤t
  · have hh:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=g) (f':=D) (a:=0) (b:=t)
      (fun y _=>(hd y).hasDerivWithinAt)
      (fun y hy=>hD y (abs_le.mpr ⟨by linarith [hy.1],hy.2.le.trans (abs_le.mp ht).2⟩))
      t ⟨ht0,le_rfl⟩
    simpa [hg0,abs_of_nonneg ht0] using hh
  · have ht':t≤0:=le_of_not_ge ht0
    have hh:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=g) (f':=D) (a:=t) (b:=0)
      (fun y _=>(hd y).hasDerivWithinAt)
      (fun y hy=>hD y (abs_le.mpr ⟨(abs_le.mp ht).1.trans hy.1,by linarith [hy.2]⟩))
      0 ⟨ht',le_rfl⟩
    simpa [hg0,abs_of_nonpos ht',norm_neg] using hh

/-- Common actual positive chart for the fourfold word. The seed
identities are literal after the one-mode matrix conjugation. -/
theorem lineSafeWord_actual_dot (e:ℝ) (u:ℝ×ℝ) (η s:ℝ)
    (hu:u≠0) (ha:u.1≠0) (hs:η=2*Real.pi*s)
    (p:LineRawPoint)
    (hreg:∀ j:Fin 4,IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u (s*p j)).det)
    (hsmall:∀ j:Fin 4,|η*p j|≤min (1/4) (1/(2*(1+|lineC e|))))
    (flip:Bool)
    (hguard:1/4<lineWordScore e (lineSigma (2*Real.pi*(u.2/u.1)))
      (lineK (2*Real.pi*(u.2/u.1))) η flip p) :
    let X:=2*Real.pi*(u.2/u.1)
    lineUnconjugate e X (lineCorrectChart e (lineSigma X) (lineK X) η
      (lineSafeWord e (lineSigma X) (lineK X) η flip p))=linePhysicalWord e u s flip p := by
  let X:=2*Real.pi*(u.2/u.1)
  let σ:=lineSigma X
  let k:=lineK X
  have hσ:1/4≤lineCubicScale σ:=(by norm_num : (1/4:ℝ)≤1/3).trans
    (lineCubicScale_lower_dot (lineSigma_le_dot X))
  unfold lineWordScore at hguard
  obtain ⟨hC,hT⟩:=lt_min_iff.mp hguard
  obtain ⟨hP,hT⟩:=lt_min_iff.mp hT
  obtain ⟨hQ,hR⟩:=lt_min_iff.mp hT
  have seed (j:Fin 4) :
      lineUnconjugate e X (lineCorrectChart e σ k η (lineSafeCurve e σ k η (p j)))=
        (modeLift e u (s*p j),s*p j) := by
    have hden:=lineRawDen_lower_dot e (lineSigma_pos_dot X).le (lineK_abs_dot X)
      ((hsmall j).trans (min_le_right _ _))
    rw [lineSafeCurve_eq_dot hσ ((by norm_num : (1/4:ℝ)≤1/2).trans hden)]
    exact lineCorrectChart_actual_mode_dot e u (s*p j) η (p j) hu ha (hreg j)
      (by rw [hs];ring) (by rw [←mul_assoc,←hs];exact hsmall j)
  have seedinv (j:Fin 4) :
      lineUnconjugate e X (lineCorrectChart e σ k η (-lineSafeCurve e σ k η (p j)))=
        lineModeInverse (modeLift e u (s*p j),s*p j) := by
    have hden:=lineRawDen_lower_dot e (lineSigma_pos_dot X).le (lineK_abs_dot X)
      ((hsmall j).trans (min_le_right _ _))
    have hsmall' := hsmall j
    have hraw:=lineRawScalar_pos_dot e (lineSigma_pos_dot X).le (lineSigma_le_dot X) (lineK_abs_dot X) hsmall'
    have hc:=lineCorrectCurveChart_eq_dot e σ k η (p j) (lineSigma_k_sq_dot X)
      (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le hden)) hraw.le
      (ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hσ))
    have hr : 0≤lineRad e σ k η (lineUncorrect σ (lineSafeCurve e σ k η (p j))) := by
      rw [lineSafeCurve_eq_dot hσ ((by norm_num : (1/4:ℝ)≤1/2).trans hden)]
      unfold lineCorrectCurve
      rw [lineUncorrect_correct_dot (ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hσ))]
      exact lineRawCurve_rad_nonneg_dot e σ k η (p j) (lineSigma_k_sq_dot X)
        (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le hden))
    rw [lineCorrectChart_inverse_exact_dot e σ k η _ hr,
      lineUnconjugate_inv_dot e X _ (lineCorrectChart_det_dot e σ k η _ hr),seed]
  change lineUnconjugate e X (lineCorrectChart e σ k η (lineSafeWord e σ k η flip p))=_
  unfold lineSafeWord
  rw [lineSafeProduct_chart_dot hσ hR,lineUnconjugate_mul_dot]
  unfold lineSafe012
  rw [lineSafeProduct_chart_dot hσ hQ,lineUnconjugate_mul_dot]
  unfold lineSafe01
  rw [lineSafeProduct_chart_dot hσ hP,lineUnconjugate_mul_dot]
  unfold lineSeed0 lineSeed1 lineSeed2 lineSeed3 linePhysicalWord linePhysicalFactor
  dsimp only [σ,k,X] at seed seedinv ⊢
  cases flip <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_false,ite_true,
    seed,seedinv]

#print axioms lineModeProduct_assoc_dot
#print axioms lineCorrectChart_zero_dot
#print axioms lineCorrectChart_det_dot
#print axioms lineCorrectChart_inverse_exact_dot
#print axioms lineUnconjugate_inv_dot
#print axioms lineCorrectChart_continuous_dot
#print axioms lineUnconjugate_continuous_dot
#print axioms lineSafeCurve_small_uniform_dot
#print axioms lineSafeWord_actual_dot
end Wigner.SupplementLine
end
