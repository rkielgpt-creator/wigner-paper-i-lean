module
public import WignerSupplementOneAxisRegularizedIBPDot

@[expose] public section

/-! # Uniform derivative cost for the actual regularized columns

The adjugate numerator is a continuous-linear map of the small
shift vector. Both its map norm and its full joint derivative norm
are bounded on the same compact normalized parameter set, including
the singular boundary compactifications σ=0 and k=0. The derivative
in the word parameter therefore still contains the small shift
factor. Only the scalar regularization costs ε⁻¹,ε⁻². -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal BigOperators

def lineMatrixCLM (A : Matrix (Fin 4) (Fin 4) ℝ) : LineRawPoint→L[ℝ]LineRawPoint :=
  A.mulVecLin.toContinuousLinearMap

theorem lineMatrixCLM_apply_dot (A : Matrix (Fin 4) (Fin 4) ℝ) (v : LineRawPoint) :
    lineMatrixCLM A v=A*ᵥv := rfl

theorem lineMatrixCLM_expansion_dot (A : Matrix (Fin 4) (Fin 4) ℝ) :
    lineMatrixCLM A=∑ i:Fin 4,∑ j:Fin 4,A i j • lineMatrixCLM (Matrix.single i j 1) := by
  ext v i
  simp [lineMatrixCLM_apply_dot,Matrix.mulVec,dotProduct,Matrix.single_apply]
  symm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem lineMatrixCLM_smooth_of_entries_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E→Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j,ContDiff ℝ ∞ (fun p=>A p i j)) :
    ContDiff ℝ ∞ (fun p=>lineMatrixCLM (A p)) := by
  rw [show (fun p => lineMatrixCLM (A p)) = (fun p => ∑ i:Fin 4,∑ j:Fin 4,A p i j • lineMatrixCLM (Matrix.single i j 1)) from funext (fun p => lineMatrixCLM_expansion_dot (A p))]
  exact ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>(hA i j).smul contDiff_const))

theorem lineDet_smooth_of_entries_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E→Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j,ContDiff ℝ ∞ (fun p=>A p i j)) :
    ContDiff ℝ ∞ (fun p=>(A p).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum (fun τ _=>contDiff_const.mul
    (contDiff_prod (fun i _=>hA (τ i) i)))

theorem lineAdj_smooth_of_entries_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E→Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j,ContDiff ℝ ∞ (fun p=>A p i j)) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun p=>(A p).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply lineDet_smooth_of_entries_dot
  intro a b
  by_cases ha : a=j
  · subst a
    simpa [Matrix.updateRow_self] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E=>(Pi.single i 1 : LineRawPoint) b))
  · simpa [Matrix.updateRow_ne ha] using hA a b

def lineCostWordInput (p : LineMotionInput) : LineJoint :=
  (((p.1,p.2.1),p.2.2.2.2.1),p.2.2.1)

def lineNumeratorMap (e : ℝ) (flip : Bool) (p : LineMotionInput) :
    LineRawPoint→L[ℝ]LineRawPoint :=
  let w:=lineCostWordInput p
  (lineMatrixCLM (lineSafeJointJac e flip w).adjugate).comp
    (lineVelocityMap e (p.1,p.2.1,p.2.2.1,p.2.2.2.1,
      lineSafeWordJoint e flip w,p.2.2.2.2.2))

@[fun_prop] theorem lineNumeratorMap_smooth_dot (e : ℝ) (flip : Bool) :
    ContDiff ℝ ∞ (lineNumeratorMap e flip) := by
  unfold lineNumeratorMap
  have hJ : ∀ i j, ContDiff ℝ ∞ (fun p : LineMotionInput=>
      lineSafeJointJac e flip (lineCostWordInput p) i j) := by
    intro i j
    exact (lineSafeJointJac_entry_smooth_dot e flip i j).comp (by unfold lineCostWordInput; fun_prop)
  have hA := lineMatrixCLM_smooth_of_entries_dot
    (fun i j=>lineAdj_smooth_of_entries_dot hJ i j)
  have hW : ContDiff ℝ ∞ (fun p : LineMotionInput=>lineSafeWordJoint e flip (lineCostWordInput p)) :=
    (lineSafeWordJoint_smooth_dot e flip).comp (by unfold lineCostWordInput; fun_prop)
  exact hA.clm_comp ((lineVelocityMap_smooth_dot e).comp (by fun_prop))

theorem lineNumeratorMap_exact_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) (t : ℝ) (p : LineRawPoint) :
    lineColumnNumerator e σ k η flip h t p=lineNumeratorMap e flip (σ,k,η,t,p,h) h := by
  unfold lineColumnNumerator lineNumeratorMap lineCostWordInput
  simp only [ContinuousLinearMap.comp_apply,lineMatrixCLM_apply_dot,
    lineSafeJointJac_fiber_dot,lineFiberJac,lineSafeWordJoint]

def lineCostPEmbed : LineRawPoint→L[ℝ]LineMotionInput :=
  (0 : LineRawPoint→L[ℝ]ℝ).prod ((0 : LineRawPoint→L[ℝ]ℝ).prod
    ((0 : LineRawPoint→L[ℝ]ℝ).prod ((0 : LineRawPoint→L[ℝ]ℝ).prod
      ((ContinuousLinearMap.id ℝ LineRawPoint).prod (0 : LineRawPoint→L[ℝ]LineRawPoint)))))

theorem lineCostPEmbed_norm_dot (v : LineRawPoint) : ‖lineCostPEmbed v‖=‖v‖ := by
  simp [lineCostPEmbed,Prod.norm_def]

theorem lineColumnNumerator_fderiv_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) (t : ℝ) (p v : LineRawPoint) :
    fderiv ℝ (lineColumnNumerator e σ k η flip h t) p v=
      (fderiv ℝ (lineNumeratorMap e flip) (σ,k,η,t,p,h) (lineCostPEmbed v)) h := by
  let q : LineMotionInput := (σ,k,η,t,0,h)
  have hp : HasFDerivAt (fun u : LineRawPoint=>(σ,k,η,t,u,h)) lineCostPEmbed p := by
    convert lineCostPEmbed.hasFDerivAt.add_const q using 1
    funext u
    simp [lineCostPEmbed,q]
  let A := ContinuousLinearMap.apply ℝ LineRawPoint h
  have hh := A.hasFDerivAt.comp p (((lineNumeratorMap_smooth_dot e flip).differentiable
    (by simp) _).hasFDerivAt.comp p hp)
  have hEq : (fun u : LineRawPoint=>A (lineNumeratorMap e flip (σ,k,η,t,u,h)))=
      lineColumnNumerator e σ k η flip h t := by
    funext u
    exact (lineNumeratorMap_exact_dot e σ k η flip h t u).symm
  simp only [Function.comp_def] at hh
  rw [hEq] at hh
  exact congrArg (fun T : LineRawPoint→L[ℝ]LineRawPoint=>T v) hh.fderiv

theorem lineColumnNumerator_smooth_dot (e σ k η : ℝ) (flip : Bool)
    (h : LineRawPoint) (t : ℝ) :
    ContDiff ℝ ∞ (lineColumnNumerator e σ k η flip h t) := by
  rw [show lineColumnNumerator e σ k η flip h t = (fun p => lineNumeratorMap e flip (σ,k,η,t,p,h) h) from funext (lineNumeratorMap_exact_dot e σ k η flip h t)]
  exact ((lineNumeratorMap_smooth_dot e flip).comp (by fun_prop)).clm_apply contDiff_const

def lineCostWindow (r : ℝ) : Set LineMotionInput :=
  Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ
    Metric.closedBall (0:LineRawPoint) r ×ˢ Metric.closedBall (0:LineRawPoint) 1

theorem lineCostWindow_compact_dot (r : ℝ) : IsCompact (lineCostWindow r) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))

/-- Uniform true column-numerator and determinant derivatives on the
entire compact normalized parameter set. The small factor ‖h‖
appears on both numerator derivatives. -/
theorem lineNumerator_cost_uniform_dot (e r : ℝ) :
    ∃ B : ℝ, 1≤B ∧ ∀ flip : Bool, ∀ σ k η t : ℝ, ∀ p h : LineRawPoint,
      (σ,k,η,t,p,h)∈lineCostWindow r →
      ∀ j : Fin 4,
      ‖lineColumnNumerator e σ k η flip h t p‖≤B*‖h‖ ∧
      ‖fderiv ℝ (lineColumnNumerator e σ k η flip h t) p (Pi.single j 1)‖≤B*‖h‖ ∧
      ‖fderiv ℝ (lineFiberDet e σ k η flip) p (Pi.single j 1)‖≤B := by
  let K:=lineCostWindow r
  have hK:=lineCostWindow_compact_dot r
  let L := fun (flip : Bool) (q : LineMotionInput)=>
    max ‖lineNumeratorMap e flip q‖
      (max ‖fderiv ℝ (lineNumeratorMap e flip) q‖
        ‖fderiv ℝ (lineJointDet e flip) (lineCostWordInput q)‖)
  have hL (flip:Bool) : Continuous (L flip) := by
    have hA := (contDiff_infty_iff_fderiv.mp (lineNumeratorMap_smooth_dot e flip)).2.continuous
    have hD := (contDiff_infty_iff_fderiv.mp (lineJointDet_smooth_dot e flip)).2.continuous
    have hn := (lineNumeratorMap_smooth_dot e flip).continuous
    have hi : Continuous lineCostWordInput := by unfold lineCostWordInput; fun_prop
    exact hn.norm.max (hA.norm.max (hD.comp hi).norm)
  obtain ⟨Bp,hp⟩:=hK.exists_bound_of_continuousOn (hL true).continuousOn
  obtain ⟨Bm,hm⟩:=hK.exists_bound_of_continuousOn (hL false).continuousOn
  let B:=max 1 (max Bp Bm)
  have hB (flip:Bool) (q:LineMotionInput) (hq:q∈K) : L flip q≤B := by
    cases flip
    · have hh:=hm q hq
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold L; positivity)] at hh
      exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hh:=hp q hq
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold L; positivity)] at hh
      exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨B,le_max_left _ _,?_⟩
  intro flip σ k η t p h hq j
  let q : LineMotionInput:=(σ,k,η,t,p,h)
  have hmap : ‖lineNumeratorMap e flip q‖≤B :=
    (le_max_left _ _).trans (hB flip q hq)
  have hder : ‖fderiv ℝ (lineNumeratorMap e flip) q‖≤B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hB flip q hq))
  have hD : ‖fderiv ℝ (lineJointDet e flip) (lineCostWordInput q)‖≤B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hB flip q hq))
  have hj : ‖(Pi.single j 1:LineRawPoint)‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases hi:i=j <;> simp [Pi.single_apply,hi]
  refine ⟨?_,?_,?_⟩
  · rw [lineNumeratorMap_exact_dot]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hmap (norm_nonneg _))
  · rw [lineColumnNumerator_fderiv_dot]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hder (by rw [lineCostPEmbed_norm_dot]; exact hj) (norm_nonneg _) (by positivity)).trans_eq (mul_one B))
  · have hM : HasFDerivAt (fun v:LineRawPoint=>(((σ,k),v),η)) lineTEmbed p := by
      convert lineTEmbed.hasFDerivAt.add_const (((σ,k),0),η) using 1
      funext v
      simp [lineTEmbed_apply_dot]
    have hC := ((lineJointDet_smooth_dot e flip).differentiable (by simp) _).hasFDerivAt.comp p hM
    have hh:=congrArg (fun A:LineRawPoint→L[ℝ]ℝ=>A (Pi.single j 1)) hC.fderiv
    change fderiv ℝ (lineFiberDet e σ k η flip) p (Pi.single j 1)=_ at hh
    rw [hh,ContinuousLinearMap.comp_apply]
    have hj' : ‖lineTEmbed (Pi.single j 1)‖≤1 := by
      simpa [lineTEmbed_apply_dot,Prod.norm_def] using hj
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hD hj' (norm_nonneg _) (by positivity)).trans_eq (mul_one B))

#print axioms lineMatrixCLM_expansion_dot
#print axioms lineMatrixCLM_smooth_of_entries_dot
#print axioms lineAdj_smooth_of_entries_dot
#print axioms lineNumeratorMap_smooth_dot
#print axioms lineNumeratorMap_exact_dot
#print axioms lineColumnNumerator_fderiv_dot
#print axioms lineColumnNumerator_smooth_dot
#print axioms lineCostWindow_compact_dot
#print axioms lineNumerator_cost_uniform_dot
end Wigner.SupplementLine
end
