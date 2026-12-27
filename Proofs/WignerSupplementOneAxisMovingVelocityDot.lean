module
public import WignerSupplementOneAxisTranslationDot

@[expose] public section

/-! # Smooth actual normalized right-translation velocity

The path remains in a common bounded chart for all real path times.
Its right derivative is pulled back using the exact inverse
derivative of the genuine chart, not a nonuniform matrix inverse
in the physical parameters. The separate shift vector is factored
out of the velocity, preserving its small norm. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Set Filter Real
open scoped Matrix Matrix.Norms.Operator ContDiff Topology

def linePathTime (t : ℝ) : ℝ :=
  t*smoothTransition (t+2)*smoothTransition (3-t)

@[fun_prop] theorem linePathTime_smooth_dot :
    ContDiff ℝ ∞ linePathTime := by
  unfold linePathTime
  exact (contDiff_id.mul (smoothTransition.contDiff.comp (by fun_prop))).mul
    (smoothTransition.contDiff.comp (by fun_prop))

theorem linePathTime_plateau_dot {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    linePathTime t=t := by
  unfold linePathTime
  rw [smoothTransition.one_of_one_le (by linarith [ht.1]),
    smoothTransition.one_of_one_le (by linarith [ht.2]),mul_one,mul_one]

theorem linePathTime_bound_dot (t : ℝ) : |linePathTime t|≤3 := by
  by_cases h₁ : t≤ -2
  · have h : smoothTransition (t+2)=0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [linePathTime,h]
  by_cases h₂ : 3≤t
  · have h : smoothTransition (3-t)=0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [linePathTime,h]
  have ht : |t|≤3 := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold linePathTime
  rw [abs_mul,abs_mul,abs_of_nonneg (smoothTransition.nonneg _),
    abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (smoothTransition.nonneg _))
    (smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans ht)

def lineProductMap (e : ℝ) : LineSafePairInput→LineRawPoint :=
  fun p=>lineSafeProduct e p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

@[fun_prop] theorem lineProductMap_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (lineProductMap e) := lineSafeProduct_smooth_dot e

def linePairFirstEmbed : LineRawPoint→L[ℝ]LineSafePairInput :=
  (0 : LineRawPoint→L[ℝ]ℝ).prod ((0 : LineRawPoint→L[ℝ]ℝ).prod
    ((0 : LineRawPoint→L[ℝ]ℝ).prod
      ((ContinuousLinearMap.id ℝ LineRawPoint).prod (0 : LineRawPoint→L[ℝ]LineRawPoint))))

def linePairSecondEmbed : LineRawPoint→L[ℝ]LineSafePairInput :=
  (0 : LineRawPoint→L[ℝ]ℝ).prod ((0 : LineRawPoint→L[ℝ]ℝ).prod
    ((0 : LineRawPoint→L[ℝ]ℝ).prod
      ((0 : LineRawPoint→L[ℝ]LineRawPoint).prod (ContinuousLinearMap.id ℝ LineRawPoint))))

def lineProductDLeft (e : ℝ) (p : LineSafePairInput) : LineRawPoint→L[ℝ]LineRawPoint :=
  (fderiv ℝ (lineProductMap e) p).comp linePairFirstEmbed

def lineProductDRight (e : ℝ) (p : LineSafePairInput) : LineRawPoint→L[ℝ]LineRawPoint :=
  (fderiv ℝ (lineProductMap e) p).comp linePairSecondEmbed

@[fun_prop] theorem lineProductDLeft_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (lineProductDLeft e) := by
  unfold lineProductDLeft
  have hF := (contDiff_infty_iff_fderiv.mp (lineProductMap_smooth_dot e)).2
  exact hF.clm_comp contDiff_const

@[fun_prop] theorem lineProductDRight_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (lineProductDRight e) := by
  unfold lineProductDRight
  have hF := (contDiff_infty_iff_fderiv.mp (lineProductMap_smooth_dot e)).2
  exact hF.clm_comp contDiff_const

theorem lineProductDLeft_exact_dot (e σ k η : ℝ) (r s : LineRawPoint) :
    lineProductDLeft e (σ,k,η,r,s)=fderiv ℝ (lineRightMap e σ k η s) r := by
  let a : LineSafePairInput := (σ,k,η,0,s)
  have hmap : HasFDerivAt (fun v : LineRawPoint=>(σ,k,η,v,s))
      linePairFirstEmbed r := by
    convert linePairFirstEmbed.hasFDerivAt.add_const a using 1
    funext v
    simp [linePairFirstEmbed,a]
  have h := ((lineProductMap_smooth_dot e).differentiable (by simp) _).hasFDerivAt.comp r hmap
  exact h.fderiv.symm

theorem lineProductDRight_exact_dot (e σ k η : ℝ) (r s : LineRawPoint) :
    lineProductDRight e (σ,k,η,r,s)=
      fderiv ℝ (lineSafeProduct e σ k η r) s := by
  let a : LineSafePairInput := (σ,k,η,r,0)
  have hmap : HasFDerivAt (fun v : LineRawPoint=>(σ,k,η,r,v))
      linePairSecondEmbed s := by
    convert linePairSecondEmbed.hasFDerivAt.add_const a using 1
    funext v
    simp [linePairSecondEmbed,a]
  have h := ((lineProductMap_smooth_dot e).differentiable (by simp) _).hasFDerivAt.comp s hmap
  exact h.fderiv.symm

abbrev LineMotionInput := ℝ×ℝ×ℝ×ℝ×LineRawPoint×LineRawPoint

def lineVelocityMap (e : ℝ) (p : LineMotionInput) : LineRawPoint→L[ℝ]LineRawPoint :=
  let σ:=p.1
  let k:=p.2.1
  let η:=p.2.2.1
  let t:=p.2.2.2.1
  let r:=p.2.2.2.2.1
  let h:=p.2.2.2.2.2
  let s:=linePathTime t • h
  (deriv linePathTime t) •
    ((lineProductDLeft e (σ,k,η,lineSafeProduct e σ k η r s,-s)).comp
      (lineProductDRight e (σ,k,η,r,s)))

@[fun_prop] theorem lineVelocityMap_smooth_dot (e : ℝ) :
    ContDiff ℝ ∞ (lineVelocityMap e) := by
  have hT : ContDiff ℝ ∞ (deriv linePathTime) :=
    (contDiff_infty_iff_deriv.mp linePathTime_smooth_dot).2
  unfold lineVelocityMap
  fun_prop

/-- This is the exact directional identity, with all nondegeneracy
and positive-chart hypotheses explicit. Only the proof, not the
smooth velocity map, uses nondegeneracy of the physical chart. -/
theorem lineVelocity_identity_dot {e σ k η t : ℝ} {r h : LineRawPoint}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : 1/4≤lineCubicScale σ)
    (hguard : 1/4<lineRightGuardScore e σ k η r (linePathTime t • h)) :
    lineProductDLeft e (σ,k,η,r,linePathTime t • h)
      (lineVelocityMap e (σ,k,η,t,r,h) h)=
    lineProductDRight e (σ,k,η,r,linePathTime t • h) (deriv linePathTime t • h) := by
  let s:=linePathTime t • h
  have hi := lineRightMap_deriv_inverse_dot he hσ hk hη hc hguard
  rw [←lineProductDLeft_exact_dot,←lineProductDLeft_exact_dot] at hi
  have hi' := congrArg (fun A : LineRawPoint→L[ℝ]LineRawPoint=>
    A (lineProductDRight e (σ,k,η,r,s) h)) hi
  change lineProductDLeft e (σ,k,η,r,s)
    (lineProductDLeft e (σ,k,η,lineSafeProduct e σ k η r s,-s)
      (lineProductDRight e (σ,k,η,r,s) h))=
      lineProductDRight e (σ,k,η,r,s) h at hi'
  change lineProductDLeft e (σ,k,η,r,s)
    (deriv linePathTime t •
      lineProductDLeft e (σ,k,η,lineSafeProduct e σ k η r s,-s)
        (lineProductDRight e (σ,k,η,r,s) h))=
      lineProductDRight e (σ,k,η,r,s) (deriv linePathTime t • h)
  rw [map_smul,hi',map_smul]

theorem lineMoving_path_derivative_dot (e σ k η t : ℝ) (r h : LineRawPoint) :
    HasDerivAt (fun u=>lineSafeProduct e σ k η r (linePathTime u • h))
      (lineProductDRight e (σ,k,η,r,linePathTime t • h) (deriv linePathTime t • h)) t := by
  have hT := (linePathTime_smooth_dot.differentiable (by simp) t).hasDerivAt
  have hup := hT.smul_const h
  have hF : DifferentiableAt ℝ (lineSafeProduct e σ k η r) (linePathTime t • h) := by
    have hs : ContDiff ℝ ∞ (lineSafeProduct e σ k η r) := by fun_prop
    exact hs.differentiable (by simp) _
  rw [lineProductDRight_exact_dot]
  have hd := hF.hasFDerivAt.comp_hasDerivAt t hup
  exact hd

#print axioms linePathTime_plateau_dot
#print axioms linePathTime_bound_dot
#print axioms lineProductMap_smooth_dot
#print axioms lineProductDLeft_smooth_dot
#print axioms lineProductDRight_smooth_dot
#print axioms lineProductDLeft_exact_dot
#print axioms lineProductDRight_exact_dot
#print axioms lineVelocityMap_smooth_dot
#print axioms lineVelocity_identity_dot
#print axioms lineMoving_path_derivative_dot
end Wigner.SupplementLine
end
