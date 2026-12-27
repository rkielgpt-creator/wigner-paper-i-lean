module
public import WignerSteinStreetActualRegularizedColumnCostDot

@[expose] public section
/-! Uniform full-word moving-path smoothing from the actual
determinant small-ball estimate and actual integrated derivative
cost. Choose ε=lam²⁰. A left-logarithmic path of size U lam⁴¹ gives
a bounded test translation error O(lam), including the determinant
bad set. This is the core quantitative input for cancelling the
outside fine-axis factor. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator BigOperators ENNReal ContDiff

section Weight
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

theorem compact_amplitude_mass_subset_dot {a:E→ℂ} {S U:Set E}
    (hS:IsCompact S) (hSm:MeasurableSet S) (hU:MeasurableSet U)
    (ha:Continuous a) (hsa:tsupport a⊆S) {A:ℝ}
    (hA:0≤A) (hBound:∀ p∈S,‖a p‖≤A) :
    (∫ p in U,‖a p‖)≤ A*(volume (S∩U)).toReal := by
  have hsa':HasCompactSupport a:=hS.of_isClosed_subset (isClosed_tsupport _) hsa
  have hI:Integrable (fun p=>‖a p‖) volume:=
    ha.norm.integrable_of_hasCompactSupport hsa'.norm
  have hE:∀ p∉S,‖a p‖=0:=fun p hp=>by
    rw [image_eq_zero_of_notMem_tsupport (fun he=>hp (hsa he)),norm_zero]
  have hFin:volume (S∩U)≠⊤:=ne_top_of_le_ne_top hS.measure_ne_top
    (measure_mono Set.inter_subset_left)
  letI:IsFiniteMeasure (volume.restrict (S∩U)):=
    ⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hFin⟩
  calc
    _=∫ p in S∩U,‖a p‖:=by
      rw [←Measure.restrict_restrict hSm]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hE).symm
    _≤∫ p in S∩U,A:=by
      apply integral_mono_ae hI.restrict (integrable_const _)
      filter_upwards [ae_restrict_mem (hSm.inter hU)] with p hp
      exact hBound p hp.1
    _=_:=by simp [integral_const,Measure.real,smul_eq_mul,mul_comm]

theorem compact_amplitude_mass_dot {a:E→ℂ} {S:Set E}
    (hS:IsCompact S) (hSm:MeasurableSet S)
    (ha:Continuous a) (hsa:tsupport a⊆S) {A:ℝ}
    (hA:0≤A) (hBound:∀ p∈S,‖a p‖≤A) :
    (∫ p,‖a p‖)≤A*(volume S).toReal := by
  simpa using compact_amplitude_mass_subset_dot (U:=Set.univ) hS hSm MeasurableSet.univ
    ha hsa hA hBound

end Weight

/-- Final smooth test estimate for the actual full independent
eighty-factor word and arbitrary compact C¹ weight satisfying an
explicit bound A. The moving path's true left-logarithmic
derivative is small in the chosen coarse frame; no Haar density
or differentiability of an adapted inverse chart is assumed. -/
theorem actualFullWord_moving_smoothing_dot (e:ℝ) :
    ∃ r lam₀ K:ℝ,0<r∧r≤1∧0<lam₀∧lam₀≤1∧1≤K∧
      ∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ∀ (a:FullParam→ℂ) (Ξ:ℝ→Aug) (u:ℝ→V5) (f:Aug→ℂ) (A U M lam:ℝ),
      1≤A→0≤U→0≤M→0<lam→lam≤lam₀→
      ContDiff ℝ 1 a→tsupport a⊆Metric.closedBall 0 r→
      (∀ p∈Metric.closedBall (0:FullParam) r,‖a p‖≤A)→
      (∀ p∈Metric.closedBall (0:FullParam) r,∀ j:Fin 5,
        ‖fderiv ℝ a p (actualLoopDirectionDot δj ηj δk ηk pick j)‖≤A)→
      ContDiff ℝ 1 Ξ→
      (∀ t,HasDerivAt Ξ (actualLeftTangentDot (Ξ t)
        (reconstruct e (max δj δk) (max ηj ηk) pick (u t))) t)→
      (∀ t∈Set.Icc (0:ℝ) 1,‖u t‖≤U*lam^41)→
      ContDiff ℝ 1 f→(∀ G,‖f G‖≤M)→
      ‖(∫ p,a p*f (groupMul (Ξ 1) (fullProduct e δj ηj δk ηk p)))-
        (∫ p,a p*f (groupMul (Ξ 0) (fullProduct e δj ηj δk ηk p)))‖≤
        K*A*(1+U)*M*lam := by
  obtain ⟨r,lam₁,Cbad,hr,hr1,hlam₁,hCbad,hSub⟩:=actualFullMinor_uniform_sublevel_dot e
  obtain ⟨Kadj,hKadj,hAdj⟩:=actualMinorAdjAction_uniform_dot e r
  let S:=Metric.closedBall (0:FullParam) r
  let V:= (volume S).toReal
  let K:=max 1 (15*Kadj^2*V+2*(Cbad+V))
  refine ⟨r,min lam₁ 1,K,hr,hr1,lt_min hlam₁ one_pos,min_le_right _ _,le_max_left _ _,?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn a Ξ u f A U M lam hA hU hM hlam hlam0
    ha hsa hAmp hAmpD hΞ hPath hu hf hfB
  let W:=actualFullMinorDot e δj ηj δk ηk pick
  let Φ:=fullProduct e δj ηj δk ηk
  let B:=(reconstruct e (max δj δk) (max ηj ηk) pick).toContinuousLinearMap
  let v:=actualLoopDirectionDot δj ηj δk ηk pick
  let ε:=lam^20
  have hlam1:lam≤1:=hlam0.trans (min_le_right _ _)
  have hε:0<ε:=pow_pos hlam _
  have hε1:ε≤1:=pow_le_one₀ hlam.le hlam1
  have hΦ:ContDiff ℝ 1 Φ:=(actualFullProduct_contDiff_dot e δj ηj δk ηk).of_le (by norm_num)
  have hW:ContDiff ℝ ∞ W:=actualFullMinor_contDiff_dot e δj ηj δk ηk pick
  have hv(j:Fin 5):‖v j‖≤1:=actualLoopDirection_norm_dot δj ηj δk ηk pick j
  have hδ:max δj δk≠0:=(hdj.1.trans_le (le_max_left _ _)).ne'
  have hη:max ηj ηk≠0:=(hhj.1.trans_le (le_max_left _ _)).ne'
  have hGeom(p:FullParam)(j:Fin 5):
      fderiv ℝ Φ p (v j)=actualRightTangentDot (Φ p) (B (W p*ᵥPi.single j 1)):=
    actualFullMinor_fderiv_dot e δj ηj δk ηk pick hδ hη hn p j
  have hS:IsCompact S:=isCompact_closedBall _ _
  have hsa':HasCompactSupport a:=hS.of_isClosed_subset (isClosed_tsupport _) hsa
  have hεS:Real.sqrt ε=lam^10:=by
    unfold ε
    rw [show (20:ℕ)=10*2 by norm_num,pow_mul,Real.sqrt_sq_eq_abs,abs_of_nonneg (pow_nonneg hlam.le _)]
  have hBad:(volume (S∩regBadSetDot ε W)).toReal≤Cbad*lam:=by
    have h:=hSub δj ηj δk ηk hdj hhj hdk hhk pick hm hn lam hlam (hlam0.trans (min_le_left _ _))
    rw [show S∩regBadSetDot ε W=ambientSublevelDot (fun p=>(W p).det) r (lam^10) by
      ext p;simp [S,regBadSetDot,ambientSublevelDot,hεS]]
    exact h
  have hBadA:(∫ p in regBadSetDot ε W,‖a p‖)≤ A*(Cbad*lam):=
    (compact_amplitude_mass_subset_dot hS measurableSet_closedBall
      (regBadSet_measurable_dot (ε:=ε) hW) ha.continuous hsa (by linarith) hAmp).trans
      (mul_le_mul_of_nonneg_left hBad (by linarith))
  have hMass:(∫ p,‖a p‖)≤ A*V:=
    compact_amplitude_mass_dot hS measurableSet_closedBall ha.continuous hsa (by linarith) hAmp
  have hCosts(s:ℝ)(hs:s∈Set.Icc (0:ℝ) 1):
      ∑ j:Fin 5,∫ p,‖fderiv ℝ (regColumnWeightDot ε W (u s) a j) p (v j)‖≤
        15*A*Kadj^2*U*V*lam:=by
    have hc:=regColumnWeight_integrated_derivative_dot hW ha (u s) v hε hε1
      hA hKadj hv hsa hAmp hAmpD
      (fun p hp=>(hAdj δj ηj δk ηk hdj hhj hdk hhk pick hm hn p
        (by simpa [Metric.mem_closedBall,dist_zero_right] using hp)).1)
      (fun p hp=>(hAdj δj ηj δk ηk hdj hhj hdk hhk pick hm hn p
        (by simpa [Metric.mem_closedBall,dist_zero_right] using hp)).2.1)
      (fun p hp=>(hAdj δj ηj δk ηk hdj hhj hdk hhk pick hm hn p
        (by simpa [Metric.mem_closedBall,dist_zero_right] using hp)).2.2)
    apply hc.trans
    calc
      _≤15*A*Kadj^2*(U*lam^41)*V/ε^2:=by
        gcongr
        exact hu s hs
      _=_:=by
        have h40:ε^2=lam^40:=by unfold ε;rw [←pow_mul]
        rw [h40,pow_succ lam 40]
        field_simp [hlam.ne']
        <;> ring
  have hTV:=actualMovingRegularizedTranslation_bound_dot Ξ Φ B u W v a f hε hM
    (show 0≤(1:ℝ) by norm_num) hΞ hΦ hW ha hsa' hf hfB hPath hGeom hCosts
  have hεle:ε≤lam:=pow_le_of_le_one hlam.le hlam1 (by decide : (20:ℕ)≠0)
  have hV:0≤V:=ENNReal.toReal_nonneg
  have hK:15*Kadj^2*V+2*(Cbad+V)≤K:=le_max_right _ _
  have hE:2*M*((∫ p in regBadSetDot ε W,‖a p‖)+ε*(∫ p,‖a p‖))≤
      2*M*(A*(Cbad*lam)+lam*(A*V)):=by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hBadA (mul_le_mul hεle hMass
      (integral_nonneg (fun p=>norm_nonneg _)) hlam.le)
  calc
    _≤1*(M*(15*A*Kadj^2*U*V*lam))+
      2*M*((∫ p in regBadSetDot ε W,‖a p‖)+ε*(∫ p,‖a p‖)):=hTV
    _≤1*(M*(15*A*Kadj^2*U*V*lam))+2*M*(A*(Cbad*lam)+lam*(A*V)):=
      add_le_add_right hE _
    _=(15*Kadj^2*U*V+2*(Cbad+V))*A*M*lam:=by ring
    _≤K*(1+U)*A*M*lam:=by
      gcongr
      calc
        _ ≤ (15*Kadj^2*V+2*(Cbad+V))*(1+U):=by
          nlinarith [mul_nonneg (sq_nonneg Kadj) hV,mul_nonneg hU (add_nonneg hCbad hV)]
        _ ≤ _:=mul_le_mul_of_nonneg_right hK (by linarith)
    _=_:=by ring

#print axioms compact_amplitude_mass_subset_dot
#print axioms actualFullWord_moving_smoothing_dot
end WignerPaperISteinStreet
