module
public import WignerSupplementOneAxisSublevelDot
public import WignerSupplementOneAxisMovingVelocityDot
public import WignerSteinStreetRegularizedAdjugateDot

@[expose] public section

/-! # Actual four-column singular-safe translation IBP

The time-dependent velocity comes from the exact normalized chart.
The adjugate acts on the four real word coordinates; no physical
frequency determinant, chart Jacobian or reciprocal is silently
treated as bounded away from zero. Trace's previously established
generic scalar reciprocal and compact moving-parameter IBP are
used at the actual finite dimension. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal BigOperators

def lineFiberJac (e σ k η : ℝ) (flip : Bool) (p : LineRawPoint) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  lineWordJacobian (lineSafeWord e σ k η flip) p

theorem lineFiberJac_det_dot (e σ k η : ℝ) (flip : Bool) (p : LineRawPoint) :
    (lineFiberJac e σ k η flip p).det=lineFiberDet e σ k η flip p := by
  unfold lineFiberDet lineJointDet lineFiberJac
  rw [lineSafeJointJac_fiber_dot]

theorem lineJacobian_apply_dot (F : LineRawPoint→LineRawPoint)
    (p v : LineRawPoint) :
    fderiv ℝ F p v=(lineWordJacobian F p)*ᵥv := by
  have hv : v=∑ j:Fin 4,v j • Pi.single j 1 := by
    funext i
    simp [Pi.single_apply]
  nth_rw 1 [hv]
  rw [map_sum]
  simp_rw [map_smul]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    lineWordJacobian]
  apply Finset.sum_congr rfl
  intro j _
  ring

def lineMovingTest (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) (f : LineRawPoint→ℂ) (t : ℝ) (p : LineRawPoint) :=
  f (lineSafeProduct e σ k η (lineSafeWord e σ k η flip p) (linePathTime t • h))

@[fun_prop] theorem lineSafeWord_smooth_dot (e σ k η : ℝ) (flip : Bool) :
    ContDiff ℝ ∞ (lineSafeWord e σ k η flip) := by
  have hi : ContDiff ℝ ∞ (fun p : LineRawPoint => (((σ,k),p),η)) := by fun_prop
  have h := (lineSafeWordJoint_smooth_dot e flip).comp hi
  exact h

theorem lineMovingTest_smooth_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) {f : LineRawPoint→ℂ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (Function.uncurry (lineMovingTest e σ k η flip h f)) := by
  apply hf.comp
  apply ContDiff.of_le (n:=∞) _ (by simp)
  fun_prop

theorem lineMovingTest_time_deriv_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) {f : LineRawPoint→ℂ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (p : LineRawPoint) :
    deriv (fun u=>lineMovingTest e σ k η flip h f u p) t=
      fderiv ℝ f (lineSafeProduct e σ k η (lineSafeWord e σ k η flip p)
        (linePathTime t • h))
      (lineProductDRight e (σ,k,η,lineSafeWord e σ k η flip p,linePathTime t • h)
        (deriv linePathTime t • h)) := by
  exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
    (lineMoving_path_derivative_dot e σ k η t (lineSafeWord e σ k η flip p) h)).deriv

theorem lineMovingTest_word_deriv_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) {f : LineRawPoint→ℂ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (p v : LineRawPoint) :
    fderiv ℝ (lineMovingTest e σ k η flip h f t) p v=
      fderiv ℝ f (lineSafeProduct e σ k η (lineSafeWord e σ k η flip p)
        (linePathTime t • h))
        (lineProductDLeft e (σ,k,η,lineSafeWord e σ k η flip p,linePathTime t • h)
          (lineFiberJac e σ k η flip p *ᵥ v)) := by
  let W:=lineSafeWord e σ k η flip
  let R:=lineRightMap e σ k η (linePathTime t • h)
  have hW : ContDiff ℝ ∞ W := lineSafeWord_smooth_dot e σ k η flip
  have hR : ContDiff ℝ ∞ R := lineRightMap_smooth_dot e σ k η _
  have hD := (hf.differentiable (by simp) _).hasFDerivAt.comp p
    ((hR.differentiable (by simp) _).hasFDerivAt.comp p
      (hW.differentiable (by simp) p).hasFDerivAt)
  have hh := congrArg (fun T : LineRawPoint→L[ℝ]ℂ=>T v) hD.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hh
  rw [lineProductDLeft_exact_dot]
  rw [lineJacobian_apply_dot W] at hh
  exact hh

def lineColumnNumerator (e σ k η : ℝ) (flip : Bool) (h : LineRawPoint)
    (t : ℝ) (p : LineRawPoint) : LineRawPoint :=
  (lineFiberJac e σ k η flip p).adjugate *ᵥ
    (lineVelocityMap e (σ,k,η,t,lineSafeWord e σ k η flip p,h) h)

def lineThetaWeight (e σ k η ε : ℝ) (flip : Bool) (a : LineRawPoint→ℂ)
    (p : LineRawPoint) : ℂ :=
  (safeThetaDot ε (lineFiberDet e σ k η flip p):ℂ)*a p

def lineColumnWeight (e σ k η ε : ℝ) (flip : Bool) (h : LineRawPoint)
    (a : LineRawPoint→ℂ) (t : ℝ) (j : Fin 4) (p : LineRawPoint) : ℂ :=
  a p*((safeRecipDot ε (lineFiberDet e σ k η flip p)*
    lineColumnNumerator e σ k η flip h t p j:ℝ):ℂ)

theorem lineColumn_exact_dot (e σ k η ε : ℝ) (flip : Bool) (h : LineRawPoint)
    (a : LineRawPoint→ℂ) (t : ℝ) (j : Fin 4) (p : LineRawPoint) :
    lineColumnWeight e σ k η ε flip h a t j p=
      a p*(safeAdjugateVecDot ε (lineFiberJac e σ k η flip p)
        (lineVelocityMap e (σ,k,η,t,lineSafeWord e σ k η flip p,h) h) j:ℂ) := by
  simp [lineColumnWeight,lineColumnNumerator,safeAdjugateVecDot,lineFiberJac_det_dot]

/-- Exact parameter IBP identity with four actual columns. It holds
on the guarded amplitude support; outside, BOTH sides vanish. -/
theorem lineRegularizedMoving_identity_dot
    {e σ k η ε : ℝ} (flip : Bool) (h : LineRawPoint) (a : LineRawPoint→ℂ)
    {f : LineRawPoint→ℂ} (hf : ContDiff ℝ 1 f)
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : 1/4≤lineCubicScale σ) (hε : 0<ε)
    (hguard : ∀ t p, a p≠0 →
      1/4<lineRightGuardScore e σ k η (lineSafeWord e σ k η flip p)
        (linePathTime t • h)) (t : ℝ) (p : LineRawPoint) :
    lineThetaWeight e σ k η ε flip a p*
      deriv (fun s=>lineMovingTest e σ k η flip h f s p) t=
      ∑ j:Fin 4,lineColumnWeight e σ k η ε flip h a t j p*
        fderiv ℝ (lineMovingTest e σ k η flip h f t) p (Pi.single j 1) := by
  by_cases ha : a p=0
  · simp [lineThetaWeight,lineColumnWeight,ha]
  rw [lineMovingTest_time_deriv_dot e σ k η flip h hf]
  simp_rw [lineMovingTest_word_deriv_dot e σ k η flip h hf,lineColumn_exact_dot]
  let r:=lineSafeWord e σ k η flip p
  let s:=linePathTime t • h
  let J:=lineFiberJac e σ k η flip p
  let U:=lineVelocityMap e (σ,k,η,t,r,h) h
  let v:=safeAdjugateVecDot ε J U
  let D:LineRawPoint→L[ℝ]ℂ:=
    (fderiv ℝ f (lineSafeProduct e σ k η r s)).comp (lineProductDLeft e (σ,k,η,r,s))
  have hv : ∑ j:Fin 4,v j • Pi.single j 1=v := by
    funext i
    simp [Pi.single_apply]
  have hsum :
      ∑ j:Fin 4,v j • (J *ᵥ Pi.single j 1)=safeThetaDot ε J.det • U := by
    have hh : ∑ j:Fin 4,v j • (J *ᵥ Pi.single j 1)=J *ᵥ v := by
      conv => rhs; rw [←hv]
      simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
    exact hh.trans (safeAdjugate_identity_dot hε J U)
  have hS := congrArg D hsum
  rw [map_sum,map_smul] at hS
  simp only [map_smul,Complex.real_smul] at hS
  have hu := lineVelocity_identity_dot he hσ hk hη hc (hguard t p ha)
  have hD : D U=fderiv ℝ f (lineSafeProduct e σ k η r s)
    (lineProductDRight e (σ,k,η,r,s) (deriv linePathTime t • h)) := by
    change fderiv ℝ f _ (lineProductDLeft e (σ,k,η,r,s) U)=_
    rw [hu]
  rw [hD] at hS
  have hdet : J.det=lineFiberDet e σ k η flip p:=lineFiberJac_det_dot _ _ _ _ _ _
  rw [hdet] at hS
  unfold lineThetaWeight
  rw [show (safeThetaDot ε (lineFiberDet e σ k η flip p):ℂ)*a p=
    a p*(safeThetaDot ε (lineFiberDet e σ k η flip p):ℂ) by ring, mul_assoc,
    ←hS,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [D,v,J,U,r,s,ContinuousLinearMap.comp_apply]
  ring

#print axioms lineFiberJac_det_dot
#print axioms lineJacobian_apply_dot
#print axioms lineMovingTest_smooth_dot
#print axioms lineMovingTest_time_deriv_dot
#print axioms lineMovingTest_word_deriv_dot
#print axioms lineColumn_exact_dot
#print axioms lineRegularizedMoving_identity_dot
end Wigner.SupplementLine
end
