module
public import WignerSteinStreetActualMovingTranslationDot

@[expose] public section
/-! Quantitative L¹ derivative bound for the actual singular-safe
regularized weighted tangent columns. The adjugate is viewed as a
continuous linear map on the exact V5 norm, avoiding any
identification of the matrix operator norm with the coordinate
sup norm. All bounds follow from the compact normalized model and
ordinary product/chain differentiation. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

def minorAdjActionDot {E:Type*} (W:E→M5) (p:E) : V5→L[ℝ] V5 :=
  matrixMulVecCLM ((W p).adjugate)

theorem minorAdjAction_contDiff_dot {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W:E→M5} (hW:ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (minorAdjActionDot W) :=
  matrixMulVecCLM.toContinuousLinearMap.contDiff.comp (adjugate_smooth_of_matrix hW)

theorem actualMinorAdjAction_uniform_dot (e R:ℝ) :
    ∃ K:ℝ,1≤K∧∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ∀ p:FullParam,‖p‖≤R→
      ‖minorAdjActionDot (actualFullMinorDot e δj ηj δk ηk pick) p‖≤K ∧
      ‖fderiv ℝ (minorAdjActionDot (actualFullMinorDot e δj ηj δk ηk pick)) p‖≤K ∧
      ‖fderiv ℝ (fun p=>(actualFullMinorDot e δj ηj δk ηk pick p).det) p‖≤K := by
  obtain ⟨D,hD,hData⟩:=actualMinorData_uniform_dot e
  let G:=minorAdjActionDot (Function.uncurry (minorModelDot e))
  have hG:ContDiff ℝ ∞ G:=minorAdjAction_contDiff_dot (minorModel_contDiff_dot e)
  obtain ⟨K0,hK0,h0⟩:=section_iteratedFDeriv_uniform_dot G hG D R 0
  obtain ⟨K1,hK1,h1⟩:=section_iteratedFDeriv_uniform_dot G hG D R 1
  obtain ⟨K2,hK2,h2⟩:=actualFullMinor_uniform_derivatives_dot e R 1
  refine ⟨max K0 (max K1 K2),hK0.trans (le_max_left _ _),?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn p hp
  let a:=actualMinorDataDot e δj ηj δk ηk pick
  have hDa:‖a‖≤D:=hData δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  have H0:=h0 a hDa p hp
  have H1:=h1 a hDa p hp
  have H2:‖fderiv ℝ (fun p=>(actualFullMinorDot e δj ηj δk ηk pick p).det) p‖≤K2:=by
    simpa [norm_iteratedFDeriv_one] using
      (h2 δj ηj δk ηk hdj hhj hdk hhk pick hm hn p hp).2
  rw [actualFullMinor_model_dot]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (le_max_left K0 _)
    simpa [norm_iteratedFDeriv_zero,G,minorAdjActionDot] using H0
  · apply le_trans _ ((le_max_left K1 K2).trans (le_max_right _ _))
    simpa [norm_iteratedFDeriv_one,G,minorAdjActionDot] using! H1
  · rw [←actualFullMinor_model_dot]
    exact H2.trans ((le_max_right K1 K2).trans (le_max_right _ _))

section Direction
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform derivative estimate at one parameter point. All three
analytic bounds involve actual derivatives; there is no freeze of
the adjugate or determinant in the calculation. -/
theorem regColumnWeight_pointwise_derivative_dot
    {W:E→M5} {a:E→ℂ} (hW:ContDiff ℝ ∞ W) (ha:ContDiff ℝ 1 a)
    (p v:E) (u:V5) (j:Fin 5) {ε A K:ℝ}
    (hε:0<ε) (hε1:ε≤1) (hA:1≤A) (hK:1≤K) (hv:‖v‖≤1)
    (ha0:‖a p‖≤A) (ha1:‖fderiv ℝ a p v‖≤A)
    (hAdj:‖minorAdjActionDot W p‖≤K)
    (hAdj':‖fderiv ℝ (minorAdjActionDot W) p‖≤K)
    (hDet':‖fderiv ℝ (fun q=>(W q).det) p‖≤K) :
    ‖fderiv ℝ (regColumnWeightDot ε W u a j) p v‖≤
      (3*A*K^2*‖u‖)/ε^2 := by
  let L:=fun t:ℝ=>p+t•v
  let D:=fun t:ℝ=>(W (L t)).det
  let J:=fun t:ℝ=>(minorAdjActionDot W (L t) u) j
  let X:=fun t:ℝ=>safeRecipDot ε (D t)*J t
  let Q:=regColumnWeightDot ε W u a j
  have hL:HasDerivAt L v 0:=by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hDetD:HasFDerivAt (fun q=>(W q).det)
      (fderiv ℝ (fun q=>(W q).det) p) p:=
    ((det_smooth_of_matrix hW).differentiable (by simp) p).hasFDerivAt
  have hD:HasDerivAt D (fderiv ℝ (fun q=>(W q).det) p v) 0:=
    hDetD.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hAP:=((minorAdjAction_contDiff_dot hW).differentiable (by simp) p).hasFDerivAt
  let P:=(ContinuousLinearMap.proj (R:=ℝ) j).comp (ContinuousLinearMap.apply ℝ V5 u)
  have hJ:HasDerivAt J
      (((fderiv ℝ (minorAdjActionDot W) p v) u) j) 0:=
    P.hasFDerivAt.comp_hasDerivAt 0 (hAP.comp_hasDerivAt_of_eq 0 hL (by simp [L]))
  have hDnorm:|fderiv ℝ (fun q=>(W q).det) p v|≤K:=
    ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans hDet'
  have hJnorm:|J 0|≤K*‖u‖:=by
    rw [show J 0=(minorAdjActionDot W p u) j by simp [J,L],←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans
      ((ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hAdj (norm_nonneg _)))
  have hJ'norm:|((fderiv ℝ (minorAdjActionDot W) p v) u) j|≤K*‖u‖:=by
    change ‖((fderiv ℝ (minorAdjActionDot W) p v) u) j‖≤_
    apply (norm_le_pi_norm _ j).trans
    apply (ContinuousLinearMap.le_opNorm _ u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)).trans hAdj'
  have hInv:1/ε≤1/ε^2:=
    (div_le_div_iff₀ hε (by positivity)).2 (by nlinarith)
  have hK' :0≤K:=le_trans zero_le_one hK
  have hK2 : K≤K^2:=by nlinarith
  have hX0:|X 0|≤K^2*‖u‖/ε^2:=by
    unfold X
    rw [abs_mul]
    calc
      _≤(1/ε)*(K*‖u‖):=mul_le_mul (safeRecip_abs_le_dot hε _) hJnorm (abs_nonneg _) (by positivity)
      _≤(1/ε^2)*(K^2*‖u‖):=mul_le_mul hInv
        (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)) (by positivity) (by positivity)
      _=_:=by ring
  have hXd:=safeRecip_product_derivative_dot hε hD hJ
  have hXd':HasDerivAt X (deriv X 0) 0:=by
    rw [show deriv X 0=_ from hXd.deriv]
    exact hXd
  have hX1:|deriv X 0|≤2*K^2*‖u‖/ε^2:=by
    calc
      _≤(1/ε^2) * |fderiv ℝ (fun q=>(W q).det) p v| * |J 0|+
        (1/ε) * |((fderiv ℝ (minorAdjActionDot W) p v) u) j|:=
        safeRecip_product_derivative_bound_dot hε hD hJ
      _≤(1/ε^2)*K*(K*‖u‖)+(1/ε^2)*(K^2*‖u‖):=by
        apply add_le_add
        · gcongr
        · exact mul_le_mul hInv (hJ'norm.trans
            (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))) (abs_nonneg _) (by positivity)
      _=_:=by ring
  have hA0:HasDerivAt (fun t=>a (L t)) (fderiv ℝ a p v) 0:=
    (ha.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hXc:HasDerivAt (fun t:ℝ=>(X t:ℂ)) (Complex.ofReal (deriv X (0:ℝ))) 0:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hXd'
  have hQ0:HasDerivAt (fun t=>Q (L t))
    (fderiv ℝ a p v*(X 0:ℂ)+a p*(Complex.ofReal (deriv X (0:ℝ)))) 0:=by
    simpa [Q,regColumnWeightDot,X,D,J,minorAdjActionDot,matrixMulVecCLM,
      safeAdjugateVecDot,Pi.smul_apply,smul_eq_mul,L] using! hA0.mul hXc
  have hB : ContDiff ℝ ∞ (fun q => (W q).adjugate *ᵥ u) :=
    (ContinuousLinearMap.apply ℝ V5 u).contDiff.comp
      ((matrixMulVecCLM.toContinuousLinearMap.contDiff).comp (adjugate_smooth_of_matrix hW))
  have hC : ContDiff ℝ ∞ (fun q => safeAdjugateVecDot ε (W q) u) :=
    ((safeRecip_contDiff_dot hε ∞).comp (det_smooth_of_matrix hW)).smul hB
  have hCQ : ContDiff ℝ 1 Q :=
    ha.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp hC j).of_le (by norm_num)))
  have hQ:=(hCQ.differentiable (by norm_num) p).hasFDerivAt
  have hQ1:=hQ.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hEq:fderiv ℝ Q p v=fderiv ℝ a p v*(X 0:ℂ)+a p*(Complex.ofReal (deriv X (0:ℝ))):=
    hQ1.deriv.symm.trans hQ0.deriv
  change ‖fderiv ℝ Q p v‖≤_
  rw [hEq]
  calc
    _≤‖fderiv ℝ a p v*(X 0:ℂ)‖+‖a p*(Complex.ofReal (deriv X (0:ℝ)))‖:=norm_add_le _ _
    _≤A*(K^2*‖u‖/ε^2)+A*(2*K^2*‖u‖/ε^2):=by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul ha1 hX0 (abs_nonneg _) (by linarith))
        (mul_le_mul ha0 hX1 (abs_nonneg _) (by linarith))
    _=_:=by ring

end Direction

section Integrated
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

/-- Exact compact derivative cost. The five parameter directions
need only have norm≤1; outside the amplitude support the derivative
of the regularized weighted column is exactly zero. -/
theorem regColumnWeight_integrated_derivative_dot {W:E→M5} {a:E→ℂ}
    (hW:ContDiff ℝ ∞ W) (ha:ContDiff ℝ 1 a)
    (u:V5) (v:Fin 5→E) {ε A K r:ℝ}
    (hε:0<ε) (hε1:ε≤1) (hA:1≤A) (hK:1≤K)
    (hv:∀ j,‖v j‖≤1) (hsa:tsupport a⊆Metric.closedBall 0 r)
    (h0:∀ p∈Metric.closedBall (0:E) r,‖a p‖≤A)
    (h1:∀ p∈Metric.closedBall (0:E) r,∀ j,‖fderiv ℝ a p (v j)‖≤A)
    (hAdj:∀ p∈Metric.closedBall (0:E) r,‖minorAdjActionDot W p‖≤K)
    (hAdj':∀ p∈Metric.closedBall (0:E) r,‖fderiv ℝ (minorAdjActionDot W) p‖≤K)
    (hDet':∀ p∈Metric.closedBall (0:E) r,‖fderiv ℝ (fun q=>(W q).det) p‖≤K) :
    ∑ j:Fin 5,∫ p,‖fderiv ℝ (regColumnWeightDot ε W u a j) p (v j)‖ ≤
      15*A*K^2*‖u‖*(volume (Metric.closedBall (0:E) r)).toReal/ε^2 := by
  let S:=Metric.closedBall (0:E) r
  have hS:IsCompact S:=isCompact_closedBall _ _
  have hBound(j:Fin 5):
      (∫ p,‖fderiv ℝ (regColumnWeightDot ε W u a j) p (v j)‖)≤
        (3*A*K^2*‖u‖/ε^2)*(volume S).toReal:=by
    let b:=regColumnWeightDot ε W u a j
    let db:=fun p=>‖fderiv ℝ b p (v j)‖
    have hsb:tsupport b⊆tsupport a:=tsupport_mul_subset_left
    have hb:ContDiff ℝ 1 b:=regColumnWeight_contDiff_dot hε u j hW ha
    have hsb':HasCompactSupport b:=hS.of_isClosed_subset (isClosed_tsupport _) (hsb.trans hsa)
    have hsd:HasCompactSupport db:=(hsb'.fderiv_apply ℝ (v j)).norm
    letI : IsFiniteMeasure (volume.restrict S):=⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
    have hdi:Integrable db (volume.restrict S):=
      ((fderiv_direction_continuous_dot hb (v j)).norm.integrable_of_hasCompactSupport hsd).restrict
    have hOutside(p:E)(hp:p∉S):db p=0:=by
      unfold db
      rw [fderiv_of_notMem_tsupport ℝ (fun he=>hp (hsa (hsb he))),
        show (0:E →L[ℝ] ℂ) (v j) = 0 by rfl,norm_zero]
    calc
      _=∫ p in S,db p:=(setIntegral_eq_integral_of_forall_compl_eq_zero hOutside).symm
      _≤∫ p in S,3*A*K^2*‖u‖/ε^2:=by
        apply integral_mono_ae hdi (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
        exact regColumnWeight_pointwise_derivative_dot hW ha p (v j) u j hε hε1 hA hK (hv j)
          (h0 p hp) (h1 p hp j) (hAdj p hp) (hAdj' p hp) (hDet' p hp)
      _=_:=by simp [integral_const,Measure.restrict_apply_univ,measureReal_def,smul_eq_mul,mul_comm]
  calc
    _≤∑ j:Fin 5,(3*A*K^2*‖u‖/ε^2)*(volume S).toReal:=
      Finset.sum_le_sum fun j _=>hBound j
    _=_:=by simp [S];ring

end Integrated

#print axioms actualMinorAdjAction_uniform_dot
#print axioms regColumnWeight_pointwise_derivative_dot
#print axioms regColumnWeight_integrated_derivative_dot
end WignerPaperISteinStreet
