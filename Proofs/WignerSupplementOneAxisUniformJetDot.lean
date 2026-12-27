module
public import WignerSupplementOneAxisWordGuardDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! # Actual uniform one-axis finite type and determinant sublevel

The safe word is globally smooth; it agrees exactly with the original
word on the compact positive chart. The small-scale determinant jet
is bounded below uniformly by comparison to the proved degree-five
limiting jet. Trace's general finite-type sublevel lemma is used in
dimension four, not an assumed new analytic scalar theorem. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal

def lineTEmbed : LineRawPoint →L[ℝ] LineJoint :=
  ((0 : LineRawPoint →L[ℝ] (ℝ×ℝ)).prod (ContinuousLinearMap.id ℝ LineRawPoint)).prod
    (0 : LineRawPoint →L[ℝ] ℝ)

theorem lineTEmbed_apply_dot (u : LineRawPoint) :
    lineTEmbed u=((0,u),0) := rfl

def lineSafeJointJac (e : ℝ) (flip : Bool) (p : LineJoint) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => fderiv ℝ (lineSafeWordJoint e flip) p (lineTEmbed (Pi.single j 1)) i

theorem lineSafeJointJac_fiber_dot (e : ℝ) (flip : Bool) (p : LineJoint) :
    lineSafeJointJac e flip p=
      lineWordJacobian (lineSafeWord e p.1.1.1 p.1.1.2 p.2 flip) p.1.2 := by
  let q : LineJoint := ((p.1.1,0),p.2)
  have he (u : LineRawPoint) : lineTEmbed u+q=((p.1.1,u),p.2) := by
    simp [lineTEmbed_apply_dot,q]
  have hmap : HasFDerivAt (fun u : LineRawPoint=>((p.1.1,u),p.2))
      lineTEmbed p.1.2 := by
    convert lineTEmbed.hasFDerivAt.add_const q using 1
    exact (funext he).symm
  have hf : DifferentiableAt ℝ (lineSafeWordJoint e flip) (((p.1.1,p.1.2),p.2)) :=
    (lineSafeWordJoint_smooth_dot e flip).differentiable (by simp) _
  have hcomp := hf.hasFDerivAt.comp p.1.2 hmap
  ext i j
  unfold lineSafeJointJac lineWordJacobian
  have hd : fderiv ℝ (lineSafeWord e p.1.1.1 p.1.1.2 p.2 flip) p.1.2=
      (fderiv ℝ (lineSafeWordJoint e flip) p).comp lineTEmbed := by
    exact hcomp.fderiv
  rw [hd]
  rfl

theorem lineSafeJointJac_entry_smooth_dot (e : ℝ) (flip : Bool) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun p : LineJoint=>lineSafeJointJac e flip p i j) := by
  let F := lineSafeWordJoint e flip
  have hF : ContDiff ℝ ∞ (fderiv ℝ F) :=
    (contDiff_infty_iff_fderiv.mp (lineSafeWordJoint_smooth_dot e flip)).2
  have hc : ContDiff ℝ ∞ (fun p : LineJoint=>fderiv ℝ F p (lineTEmbed (Pi.single j 1))) :=
    hF.clm_apply contDiff_const
  exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i).contDiff.comp hc

def lineJointDet (e : ℝ) (flip : Bool) (p : LineJoint) : ℝ :=
  (lineSafeJointJac e flip p).det

theorem lineJointDet_smooth_dot (e : ℝ) (flip : Bool) :
    ContDiff ℝ ∞ (lineJointDet e flip) := by
  unfold lineJointDet
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum (fun p _ =>
    contDiff_const.mul (contDiff_prod (fun i _ =>
      lineSafeJointJac_entry_smooth_dot e flip (p i) i)))

def lineReverseDiag : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1,-1,-1,1]

def lineReverseCLM : LineRawPoint →L[ℝ] LineRawPoint :=
  (show LineRawPoint →ₗ[ℝ] LineRawPoint from
    {toFun := lineReverseCoordinates
     map_add' := fun r s => by
       funext i; fin_cases i <;> simp [lineReverseCoordinates,add_comm]
     map_smul' := fun a r => by
       funext i; fin_cases i <;> simp [lineReverseCoordinates]}).toContinuousLinearMap

theorem lineReverseCLM_apply_dot (r : LineRawPoint) :
    lineReverseCLM r=lineReverseDiag *ᵥ r := by
  funext i
  fin_cases i <;> simp [lineReverseCLM,lineReverseDiag,lineReverseCoordinates,
    Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem lineLimitMinusJacobian_det_dot (t : LineRawPoint) :
    (lineWordJacobian lineLimitMinusWord t).det= -(lineLimitJacobian t).det := by
  have he : lineLimitMinusWord=fun t=>lineReverseCLM (lineLimitWordPolynomial t) :=
    funext lineLimitMinusWord_poly_dot
  have hJ : lineWordJacobian lineLimitMinusWord t=lineReverseDiag*lineLimitJacobian t := by
    rw [he]
    ext i j
    have hF := (lineLimitWordPolynomial_smooth_dot.differentiable (by simp) t).hasFDerivAt
    have h := lineReverseCLM.hasFDerivAt.comp t hF
    unfold lineWordJacobian
    have hf := h.fderiv
    simp only [Function.comp_def] at hf
    rw [hf]
    change lineReverseCLM (fderiv ℝ lineLimitWordPolynomial t (Pi.single j 1)) i=_
    rw [lineReverseCLM_apply_dot]
    have hD : lineWordJacobian lineLimitWordPolynomial t=lineLimitJacobian t :=
      lineLimitWordJacobian_eq_dot t
    have hE (k : Fin 4) :
        fderiv ℝ lineLimitWordPolynomial t (Pi.single j 1) k=lineLimitJacobian t k j :=
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ=>A k j) hD
    simp only [Matrix.mulVec,Matrix.mul_apply,dotProduct,hE]
  rw [hJ,Matrix.det_mul,lineReverseDiag,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem lineSafeWord_eta_zero_dot (e σ k : ℝ) (flip : Bool)
    (hσ : σ≤1) (t : LineRawPoint) :
    lineSafeWord e σ k 0 flip t=
      if flip then lineLimitMinusWord t else lineLimitPlusWord t := by
  have hc : 0<lineCubicScale σ := (by norm_num : (0:ℝ)<1/3).trans_le (lineCubicScale_lower_dot hσ)
  have hs : 1/4<lineWordScore e σ k 0 flip t := by
    rw [lineWordScore_eta_zero_dot]
    exact lt_min ((by norm_num : (1/4:ℝ)<1/3).trans_le (lineCubicScale_lower_dot hσ))
      (by norm_num)
  rw [lineSafeWord_exact_dot hs]
  cases flip <;> simp [linePlusWord_eta_zero_dot _ _ _ hc.ne',
    lineMinusWord_eta_zero_dot _ _ _ hc.ne']

theorem lineJointDet_eta_zero_dot (e σ k : ℝ) (flip : Bool)
    (hσ : σ≤1) (t : LineRawPoint) :
    lineJointDet e flip (((σ,k),t),0)=
      if flip then -(lineLimitJacobian t).det else (lineLimitJacobian t).det := by
  unfold lineJointDet
  rw [lineSafeJointJac_fiber_dot]
  cases flip
  · have h : lineSafeWord e σ k 0 false=lineLimitPlusWord := by
      funext u
      simpa using lineSafeWord_eta_zero_dot e σ k false hσ u
    rw [h,lineActualLimitWordJacobian_eq_dot]
    rfl
  · have h : lineSafeWord e σ k 0 true=lineLimitMinusWord := by
      funext u
      simpa using lineSafeWord_eta_zero_dot e σ k true hσ u
    rw [h,lineLimitMinusJacobian_det_dot]
    rfl

def lineUnitDirection : LineRawPoint := (1/2:ℝ) • lineFiniteTypeDirection

theorem lineUnitDirection_norm_dot : ‖lineUnitDirection‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  fin_cases i <;> norm_num [lineUnitDirection,lineFiniteTypeDirection,Real.norm_eq_abs]

/-- Trace's affine-line identity, specialized from line_iteratedDeriv_ordered_dot. -/
theorem lineAffine_iteratedFDeriv_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (p v : E) :
    iteratedDeriv n (fun a : ℝ=>f (p+a • v)) 0=
      iteratedFDeriv ℝ n f p (fun _=>v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let H := fun z : E => f (p + z)
  have hH : ContDiff ℝ ∞ H := hf.comp (contDiff_const.add contDiff_id)
  have hE : (fun s : ℝ => f (p + s • v)) = H ∘ L := rfl
  rw [hE, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hH 0 (by simp)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,H,L,iteratedFDeriv_comp_add_left]

theorem lineLimitDet_unit_fifth_dot (t : LineRawPoint) :
    iteratedDeriv 5 (fun s : ℝ=>(lineLimitJacobian (t+s • lineUnitDirection)).det) 0=
      -(135/1024:ℝ) := by
  let g := fun s : ℝ=>(lineLimitJacobian (t+s • lineFiniteTypeDirection)).det
  have hg : ContDiff ℝ 5 g := by
    unfold g
    simp_rw [lineLimitDet_eq_poly_dot]
    unfold lineDetTerms
    simp only [lineDetSum,List.foldr_cons,List.foldr_nil,lineDetMonomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h : (fun s : ℝ=>(lineLimitJacobian (t+s • lineUnitDirection)).det)=
      fun s => g ((1/2:ℝ)*s) := by
    funext s
    simp [g,lineUnitDirection,smul_smul,mul_comm]
  rw [h,iteratedDeriv_comp_const_mul hg]
  simp only [mul_zero,g,lineLimitDet_fifth_dot]
  norm_num

def lineJointJet (e : ℝ) (flip : Bool) (p : LineJoint) : ℝ :=
  iteratedFDeriv ℝ 5 (lineJointDet e flip) p (fun _=>lineTEmbed lineUnitDirection)

theorem lineJointJet_continuous_dot (e : ℝ) (flip : Bool) :
    Continuous (lineJointJet e flip) := by
  unfold lineJointJet
  have h := (lineJointDet_smooth_dot e flip).continuous_iteratedFDeriv (m:=5) (by simp)
  fun_prop

theorem lineJointJet_eta_zero_dot (e σ k : ℝ) (flip : Bool) (hσ : σ≤1)
    (t : LineRawPoint) :
    |lineJointJet e flip (((σ,k),t),0)|=135/1024 := by
  unfold lineJointJet
  rw [←lineAffine_iteratedFDeriv_dot _ (lineJointDet_smooth_dot e flip)]
  have he (s : ℝ) :
      (((σ,k),t),0)+s • lineTEmbed lineUnitDirection=(((σ,k),t+s • lineUnitDirection),0) := by
    simp [lineTEmbed_apply_dot]
  simp_rw [he,lineJointDet_eta_zero_dot e σ k flip hσ]
  cases flip <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,lineLimitDet_unit_fifth_dot] <;>
    norm_num <;> rw [lineLimitDet_unit_fifth_dot] <;> norm_num

/-- A single radius for the genuine uniform lower directional jet,
with the exact compact parameter set and arbitrary large fixed
parameter ball. -/
theorem lineFiniteType_uniform_dot (e L : ℝ) :
    ∃ η₀ : ℝ, 0<η₀ ∧
      ∀ σ k : ℝ, σ∈Icc (0:ℝ) 1 → k∈Icc (-(1/2:ℝ)) (1/2) →
      ∀ t : LineRawPoint, ‖t‖≤L → ∀ η : ℝ, |η|≤η₀ →
      ∀ flip : Bool, (1/16:ℝ)≤|lineJointJet e flip (((σ,k),t),η)| := by
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)) ×ˢ
    Metric.closedBall (0:LineRawPoint) L
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have h (flip : Bool) : ∃ a : ℝ, 0<a ∧ ∀ p∈K, ∀ η : ℝ, |η|≤a →
      1/16 < |lineJointJet e flip (p,η)| := by
    apply compact_tube (p:=fun z : LineJoint=>1/16 < |lineJointJet e flip z|) hK
    intro p hp
    have h0 : (1/16:ℝ) < |lineJointJet e flip (p,0)| := by
      rw [lineJointJet_eta_zero_dot e p.1.1 p.1.2 flip hp.1.1.2 p.2]
      norm_num
    exact (lineJointJet_continuous_dot e flip).abs.continuousAt.eventually
      (isOpen_Ioi.mem_nhds h0)
  obtain ⟨a,ha,h₁⟩ := h false
  obtain ⟨b,hb,h₂⟩ := h true
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro σ k hσ hk t ht η hη flip
  have hp : ((σ,k),t)∈K :=
    ⟨⟨hσ,hk⟩,by simpa [Metric.mem_closedBall,dist_zero_right] using ht⟩
  cases flip
  · exact (h₁ _ hp η (hη.trans (min_le_left _ _))).le
  · exact (h₂ _ hp η (hη.trans (min_le_right _ _))).le

#print axioms lineTEmbed_apply_dot
#print axioms lineSafeJointJac_fiber_dot
#print axioms lineSafeJointJac_entry_smooth_dot
#print axioms lineJointDet_smooth_dot
#print axioms lineReverseCLM_apply_dot
#print axioms lineLimitMinusJacobian_det_dot
#print axioms lineSafeWord_eta_zero_dot
#print axioms lineJointDet_eta_zero_dot
#print axioms lineUnitDirection_norm_dot
#print axioms lineAffine_iteratedFDeriv_dot
#print axioms lineLimitDet_unit_fifth_dot
#print axioms lineJointJet_continuous_dot
#print axioms lineJointJet_eta_zero_dot
#print axioms lineFiniteType_uniform_dot
end Wigner.SupplementLine
end
