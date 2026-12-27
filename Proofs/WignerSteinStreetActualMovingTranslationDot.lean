module
public import WignerSteinStreetActualMinorAmbientSublevelDot

@[expose] public section
/-! Moving-path determinant regularization, not a fixed exponential
chart. The left logarithmic derivative of the translating path may
vary with time, so the integration-by-parts coefficient depends on
time too, but its parameter derivative never differentiates time.
This is exactly what is needed for cancelling the fine axis of one
reserved outside Cayley factor. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace MeasureTheory
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

section Moving
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

/-- Time-dependent compact vector fields in the parameter IBP.
Their derivative cost is bounded at each time; no smoothness in
time of b itself is required. -/
theorem compact_parameter_moving_translation_bound_dot {m:ℕ}
    (a:E→ℂ) (b:ℝ→Fin m→E→ℂ) (v:Fin m→E) (F:ℝ→E→ℂ)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a)
    (hb:∀ t j,ContDiff ℝ 1 (b t j)) (hsb:∀ t j,HasCompactSupport (b t j))
    (hF:ContDiff ℝ 1 (Function.uncurry F))
    (he:∀ t p,a p*deriv (fun s=>F s p) t=∑ j,b t j p*fderiv ℝ (F t) p (v j))
    {M t K:ℝ} (hM:0≤M) (ht:0≤t)
    (hbound:∀ s p,‖F s p‖≤M)
    (hcost:∀ s∈Set.Icc 0 t,∑ j,∫ p,‖fderiv ℝ (b s j) p (v j)‖≤K) :
    ‖(∫ p,a p*F t p)-(∫ p,a p*F 0 p)‖≤t*(M*K) := by
  let I:=fun s=>∫ p,a p*F s p
  let D:=fun s=>∫ p,a p*deriv (fun y=>F y p) s
  have hD(s:ℝ):HasDerivAt I (D s) s:=
    compact_weighted_parameter_derivative_dot a F ha hsa hF s
  have hC(s:ℝ):ContDiff ℝ 1 (F s):=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hbnd(s:ℝ)(hs:s∈Set.Icc 0 t):‖D s‖≤M*K:=by
    unfold D
    simp_rw [he]
    rw [integral_finsetSum]
    · apply (norm_sum_le _ _).trans
      calc
        _ ≤ M*∑ j,∫ p,‖fderiv ℝ (b s j) p (v j)‖:=by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _=>compactC1_parameter_ibp_bound_dot
            (b s j) (F s) (v j) (hb s j) (hsb s j) (hC s) hM (hbound s)
        _ ≤ M*K:=mul_le_mul_of_nonneg_left (hcost s hs) hM
    · intro j _
      exact (compactC1_parameter_ibp_dot (b s j) (F s) (v j)
        (hb s j) (hsb s j) (hC s)).1
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=I) (f':=D) (a:=0) (b:=t)
    (fun s _=>(hD s).hasDerivWithinAt) (fun s hs=>hbnd s ⟨hs.1,hs.2.le⟩) t
    (Set.mem_Icc.mpr ⟨ht,le_rfl⟩)
  simpa [I,mul_comm] using hh

def actualMovingTestDot (Ξ:ℝ→Aug) (Φ:E→Aug) (f:Aug→ℂ) (t:ℝ) (p:E):ℂ :=
  f (groupMul (Ξ t) (Φ p))

theorem actualMovingTest_contDiff_dot (Ξ:ℝ→Aug) (Φ:E→Aug) (f:Aug→ℂ)
    (hΞ:ContDiff ℝ 1 Ξ) (hΦ:ContDiff ℝ 1 Φ) (hf:ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (Function.uncurry (actualMovingTestDot Ξ Φ f)) :=
  hf.comp ((actualGroupMul_contDiff_dot 1).comp
    ((hΞ.comp contDiff_fst).prodMk (hΦ.comp contDiff_snd)))

theorem actualMovingTest_deriv_dot (Ξ:ℝ→Aug) (Φ:E→Aug) (f:Aug→ℂ)
    (B:V5→L[ℝ] Aug) (u:ℝ→V5) (hf:ContDiff ℝ 1 f)
    (hΞ:∀ t,HasDerivAt Ξ (actualLeftTangentDot (Ξ t) (B (u t))) t)
    (t:ℝ) (p:E) :
    deriv (fun s=>actualMovingTestDot Ξ Φ f s p) t=
      fderiv ℝ f (groupMul (Ξ t) (Φ p))
        (actualLeftTangentDot (Ξ t) (actualRightTangentDot (Φ p) (B (u t)))) := by
  have hA:HasDerivAt (fun s=>groupMul (Ξ s) (Φ p))
      (actualLeftTangentDot (Ξ t) (actualRightTangentDot (Φ p) (B (u t)))) t:=by
    simpa [groupMul,actualLeftTangent_apply_dot,actualRightTangent_apply_dot,mul_assoc] using!
      (matrixHasDerivAt_mul_const_dot (hΞ t).fst (Φ p).1).prodMk (HasDerivAt.add_const (Φ p).2 (hΞ t).snd)
  have hF:HasFDerivAt f (fderiv ℝ f (groupMul (Ξ t) (Φ p))) (groupMul (Ξ t) (Φ p)):=
    (hf.differentiable (by norm_num) _).hasFDerivAt
  exact (hF.comp_hasDerivAt t hA).deriv

theorem actualMovingTest_fderiv_dot (Ξ:ℝ→Aug) (Φ:E→Aug) (f:Aug→ℂ)
    (hΦ:ContDiff ℝ 1 Φ) (hf:ContDiff ℝ 1 f) (t:ℝ) (p v:E) :
    fderiv ℝ (actualMovingTestDot Ξ Φ f t) p v=
      fderiv ℝ f (groupMul (Ξ t) (Φ p))
        (actualLeftTangentDot (Ξ t) (fderiv ℝ Φ p v)) := by
  have hF:HasFDerivAt f (fderiv ℝ f (groupMul (Ξ t) (Φ p))) (groupMul (Ξ t) (Φ p)):=
    (hf.differentiable (by norm_num) _).hasFDerivAt
  have hD:=hF.comp p ((actualFixedLeft_hasFDerivAt_dot (Ξ t) (Φ p)).comp p
    (hΦ.differentiable (by norm_num) p).hasFDerivAt)
  exact congrArg (fun D:E→L[ℝ]ℂ=>D v) hD.fderiv

/-- The left-logarithmic path derivative has exact right-tangent
regularized column expansion after left multiplication. In
particular a moving fine Cayley factor need never be written as
a differentiable parameter-dependent inverse chart. -/
theorem actualMovingRegularized_identity_dot
    (Ξ:ℝ→Aug) (Φ:E→Aug) (f:Aug→ℂ) (B:V5→L[ℝ] Aug)
    (u:ℝ→V5) (W:E→M5) (v:Fin 5→E)
    (hΦ:ContDiff ℝ 1 Φ) (hf:ContDiff ℝ 1 f)
    (hΞ:∀ t,HasDerivAt Ξ (actualLeftTangentDot (Ξ t) (B (u t))) t)
    (hT:∀ p j,fderiv ℝ Φ p (v j)=actualRightTangentDot (Φ p) (B (W p*ᵥPi.single j 1)))
    (a:E→ℂ) {ε:ℝ} (hε:0<ε) (t:ℝ) (p:E) :
    regThetaWeightDot ε W a p*deriv (fun s=>actualMovingTestDot Ξ Φ f s p) t=
      ∑ j:Fin 5,regColumnWeightDot ε W (u t) a j p*
        fderiv ℝ (actualMovingTestDot Ξ Φ f t) p (v j) := by
  rw [actualMovingTest_deriv_dot Ξ Φ f B u hf hΞ]
  simp_rw [actualMovingTest_fderiv_dot Ξ Φ f hΦ hf,hT]
  let D:=(fderiv ℝ f (groupMul (Ξ t) (Φ p))).comp (actualLeftTangentDot (Ξ t))
  have hh:=regularizedActualRightTangent_dot B D (Φ p) (W p) hε (u t)
  have hC:(∑ j:Fin 5,(safeAdjugateVecDot ε (W p) (u t) j:ℂ)*
      D (actualRightTangentDot (Φ p) (B (W p*ᵥPi.single j 1))))=
      (safeThetaDot ε (W p).det:ℂ)*D (actualRightTangentDot (Φ p) (B (u t))) := by
    simpa [Complex.real_smul] using hh
  unfold regThetaWeightDot
  calc
    _=a p*((safeThetaDot ε (W p).det:ℂ)*D (actualRightTangentDot (Φ p) (B (u t)))):=by
      simp [D];ring
    _=a p*∑ j:Fin 5,(safeAdjugateVecDot ε (W p) (u t) j:ℂ)*
      D (actualRightTangentDot (Φ p) (B (W p*ᵥPi.single j 1))):=by rw [hC]
    _=_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [regColumnWeightDot,D,ContinuousLinearMap.comp_apply]
      ring

/-- Time-varying actual smooth translated test estimate with exact
geometric bad amplitude mass and uniform column derivative cost. -/
theorem actualMovingRegularizedTranslation_bound_dot
    (Ξ:ℝ→Aug) (Φ:E→Aug) (B:V5→L[ℝ] Aug) (u:ℝ→V5)
    (W:E→M5) (v:Fin 5→E) (a:E→ℂ) (f:Aug→ℂ)
    {ε M t K:ℝ} (hε:0<ε) (hM:0≤M) (ht:0≤t)
    (hΞ:ContDiff ℝ 1 Ξ) (hΦ:ContDiff ℝ 1 Φ) (hW:ContDiff ℝ ∞ W)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a) (hf:ContDiff ℝ 1 f)
    (hfB:∀ G,‖f G‖≤M)
    (hPath:∀ s,HasDerivAt Ξ (actualLeftTangentDot (Ξ s) (B (u s))) s)
    (hT:∀ p j,fderiv ℝ Φ p (v j)=actualRightTangentDot (Φ p) (B (W p*ᵥPi.single j 1)))
    (hCost:∀ s∈Set.Icc 0 t,∑ j:Fin 5,∫ p,‖fderiv ℝ (regColumnWeightDot ε W (u s) a j) p (v j)‖≤K) :
    ‖(∫ p,a p*actualMovingTestDot Ξ Φ f t p)-
      (∫ p,a p*actualMovingTestDot Ξ Φ f 0 p)‖≤
      t*(M*K)+2*M*((∫ p in regBadSetDot ε W,‖a p‖)+ε*(∫ p,‖a p‖)) := by
  let F:=actualMovingTestDot Ξ Φ f
  let I:=fun s=>∫ p,a p*F s p
  let J:=fun s=>∫ p,regThetaWeightDot ε W a p*F s p
  let R:=∫ p,regBadWeightDot ε W a p
  have hF:=actualMovingTest_contDiff_dot Ξ Φ f hΞ hΦ hf
  have hFB(s:ℝ)(p:E):‖F s p‖≤M:=hfB _
  have hJ:‖J t-J 0‖≤t*(M*K):=
    compact_parameter_moving_translation_bound_dot (regThetaWeightDot ε W a)
      (fun s=>regColumnWeightDot ε W (u s) a) v F
      (regThetaWeight_contDiff_dot hε hW ha) hsa.mul_left
      (fun s j=>regColumnWeight_contDiff_dot hε (u s) j hW ha) (fun s j=>hsa.mul_right)
      hF (fun s p=>actualMovingRegularized_identity_dot Ξ Φ f B u W v hΦ hf hPath hT a hε s p)
      hM ht hFB hCost
  have hR(s:ℝ):‖I s-J s‖≤M*R:=
    regGoodReplacement_bound_dot hε hW ha hsa
      (hF.comp (contDiff_const.prodMk contDiff_id)).continuous hM (hFB s)
  have hd:=regBadWeight_bound_dot hε hW ha.continuous hsa
  change ‖I t-I 0‖≤_
  rw [show I t-I 0=(I t-J t)+(J t-J 0)+(J 0-I 0) by abel]
  calc
    _≤(‖I t-J t‖+‖J t-J 0‖)+‖J 0-I 0‖:=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _≤M*R+t*(M*K)+M*R:=add_le_add (add_le_add (hR t) hJ)
      (by rw [norm_sub_rev];exact hR 0)
    _=t*(M*K)+2*M*R:=by ring
    _≤_:=add_le_add_right (mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*M)) _

end Moving
#print axioms compact_parameter_moving_translation_bound_dot
#print axioms actualMovingTest_deriv_dot
#print axioms actualMovingRegularized_identity_dot
#print axioms actualMovingRegularizedTranslation_bound_dot
end WignerPaperISteinStreet
