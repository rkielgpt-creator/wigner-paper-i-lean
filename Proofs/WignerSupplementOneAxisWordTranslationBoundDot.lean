module
public import WignerSteinStreetActualMovingTranslationDot
public import WignerSupplementOneAxisColumnCostDot

@[expose] public section

/-! # Actual normalized word translation estimate

A bounded C¹ test is moved through the actual right-translation
path. The common four-word determinant sublevel is proved, the
regularized column derivative cost is proved, and the singular
remainder is paid by its actual bad mass. The final estimate is
uniform in the test and in the degenerating chart parameters with
nondegeneracy used only for the local algebraic inverse. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal BigOperators

/-- Uniform sublevel control for the exact actual safe normalized
word; the same bound works for either alternating orientation and
all compactification and dyadic parameters. -/
theorem lineWord_sublevel_uniform_dot (e : ℝ) {r : ℝ} (hr : 0<r) :
    ∃ η₀ lam₀ C : ℝ, 0<η₀ ∧ 0<lam₀ ∧ 0≤C ∧
      ∀ σ k : ℝ, σ∈Icc (0:ℝ) 1 → k∈Icc (-(1/2:ℝ)) (1/2) →
      ∀ η : ℝ, |η|≤η₀ → ∀ flip : Bool, ∀ lam : ℝ, 0<lam → lam≤lam₀ →
        (volume (ambientSublevelDot (lineFiberDet e σ k η flip) r (lam^10))).toReal≤C*lam := by
  obtain ⟨η₀,hη₀,hJet⟩ := lineFiniteType_uniform_dot e (3*r)
  let c : ℝ := 1/16
  have hc : 0<c := by norm_num [c]
  let a : ℝ := 2+2/c
  have ha : 0<a := by dsimp [a]; positivity
  let lam₀ := min 1 (c/2)
  let C : ℝ := (volume (Metric.closedBall (0:LineRawPoint) (2*r))).toReal*
    (2^5:ℕ)*(2*a)/(2*r)
  refine ⟨η₀,lam₀,C,hη₀,lt_min one_pos (by positivity),by positivity,?_⟩
  intro σ k hσ hk η hη flip lam hlam hlam₀
  have hh := finiteType_power_choice_dot hc hlam (hlam₀.trans (min_le_left _ _))
    (hlam₀.trans (min_le_right _ _)) (by decide : (5:ℕ)≤10)
  have hD := ambient_finiteType_sublevel_dot (lineFiberDet e σ k η flip)
    (lineFiberDet_smooth_dot e σ k η flip) hr (mul_pos ha hlam)
    (pow_nonneg hlam.le _) lineUnitDirection lineUnitDirection_norm_dot 5
    (fun p hp => by
      rw [lineFiberJet_exact_dot]
      exact hJet σ k hσ hk p hp η hη flip)
    hh
  apply hD.trans_eq
  dsimp [C,a]
  ring

#print axioms lineWord_sublevel_uniform_dot

theorem lineWord_bound_uniform_dot (e r : ℝ) :
    ∃ L : ℝ, 3≤L ∧ ∀ flip : Bool, ∀ σ k η : ℝ,
      σ∈Icc (0:ℝ) 1→k∈Icc (-(1/2:ℝ)) (1/2)→|η|≤1→
      ∀ p : LineRawPoint,‖p‖≤r→‖lineSafeWord e σ k η flip p‖≤L := by
  let K : Set LineJoint :=
    ((Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)) ×ˢ Metric.closedBall (0:LineRawPoint) r) ×ˢ
      Icc (-1:ℝ) 1
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _)).prod isCompact_Icc
  obtain ⟨Cp,hp⟩:=hK.exists_bound_of_continuousOn
    (lineSafeWordJoint_smooth_dot e true).continuous.continuousOn
  obtain ⟨Cm,hm⟩:=hK.exists_bound_of_continuousOn
    (lineSafeWordJoint_smooth_dot e false).continuous.continuousOn
  refine ⟨max 3 (max Cp Cm),le_max_left _ _,?_⟩
  intro flip σ k η hσ hk hη p hp'
  have hq : (((σ,k),p),η)∈K :=
    ⟨⟨⟨hσ,hk⟩,by simpa [Metric.mem_closedBall,dist_zero_right] using hp'⟩,abs_le.mp hη⟩
  cases flip
  · exact (hm _ hq).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hp _ hq).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem lineCompactSupport_of_ball_dot {r : ℝ} {a : LineRawPoint→ℂ}
    (hs : ∀ p,r<‖p‖→a p=0) : HasCompactSupport a := by
  apply (isCompact_closedBall (0:LineRawPoint) r).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h=>hp (hs p h))

def lineBadWeight (e σ k η ε : ℝ) (flip : Bool) (a : LineRawPoint→ℂ)
    (p : LineRawPoint) : ℝ :=
  ‖a p‖*(1-safeThetaDot ε (lineFiberDet e σ k η flip p))

theorem lineBadWeight_integrable_dot (e σ k η : ℝ) {ε : ℝ} (hε : 0<ε)
    (flip:Bool) {a : LineRawPoint→ℂ} (ha : Continuous a) (hs : HasCompactSupport a) :
    Integrable (lineBadWeight e σ k η ε flip a) volume := by
  have hT := (safeTheta_contDiff_dot hε 1).continuous.comp
    (lineFiberDet_smooth_dot e σ k η flip).continuous
  exact (ha.norm.mul (continuous_const.sub hT)).integrable_of_hasCompactSupport hs.norm.mul_right

theorem lineBadWeight_bound_dot (e σ k η : ℝ) {ε r A : ℝ}
    (hε : 0<ε) (hA : 0≤A) (flip:Bool)
    {a:LineRawPoint→ℂ} (ha:Continuous a) (hs:∀ p,r<‖p‖→a p=0)
    (ha0:∀ p,‖a p‖≤A) :
    (∫ p,lineBadWeight e σ k η ε flip a p)≤
      A*(volume (ambientSublevelDot (lineFiberDet e σ k η flip) r (Real.sqrt ε))).toReal+
        ε*A*(volume (Metric.closedBall (0:LineRawPoint) r)).toReal := by
  let K:=Metric.closedBall (0:LineRawPoint) r
  let S:=ambientSublevelDot (lineFiberDet e σ k η flip) r (Real.sqrt ε)
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hS:MeasurableSet S:=hK.measurableSet.inter
    ((isClosed_le (lineFiberDet_smooth_dot e σ k η flip).continuous.abs continuous_const).measurableSet)
  have hSK:S⊆K:=inter_subset_left
  have hIK:Integrable (K.indicator (fun _ : LineRawPoint=>ε*A)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hIS:Integrable (S.indicator (fun _ : LineRawPoint=>A)) volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const ((measure_mono hSK).trans_lt hK.measure_lt_top).ne)
  have hpt (p:LineRawPoint) : lineBadWeight e σ k η ε flip a p≤
    S.indicator (fun _=>A) p+K.indicator (fun _=>ε*A) p := by
    by_cases hp:p∈K
    · rw [Set.indicator_of_mem hp]
      by_cases hbad:p∈S
      · rw [Set.indicator_of_mem hbad]
        have ht := safeTheta_bounds_dot hε (lineFiberDet e σ k η flip p)
        unfold lineBadWeight
        exact ((mul_le_of_le_one_right (norm_nonneg _) (by linarith [ht.1])).trans
          (ha0 p)).trans (le_add_of_nonneg_right (mul_nonneg hε.le hA))
      · rw [Set.indicator_of_notMem hbad,zero_add]
        have hx : Real.sqrt ε≤|lineFiberDet e σ k η flip p| :=
          le_of_lt (lt_of_not_ge fun h=>hbad ⟨hp,h⟩)
        unfold lineBadWeight
        have ht := safeTheta_residual_small_dot hε hx
        exact (mul_le_mul (ha0 p) ht
          (sub_nonneg.mpr (safeTheta_bounds_dot hε _).2) hA).trans_eq (mul_comm A ε)
    · have hzero:=hs p (by simpa [K,Metric.mem_closedBall,dist_zero_right,not_le] using hp)
      rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (fun h=>hp (hSK h))]
      simp [lineBadWeight,hzero]
  calc
    _≤∫ p,S.indicator (fun _=>A) p+K.indicator (fun _=>ε*A) p :=
      integral_mono (lineBadWeight_integrable_dot e σ k η hε flip ha
        (lineCompactSupport_of_ball_dot hs)) (hIS.add hIK) hpt
    _=_:=by
      rw [integral_add hIS hIK,integral_indicator hS,integral_indicator hK.measurableSet]
      simp [integral_const,Measure.real,smul_eq_mul,S,K]
      ring

theorem lineGoodReplacement_bound_dot (e σ k η : ℝ) {ε M : ℝ}
    (hε : 0<ε) (hM : 0≤M) (flip : Bool)
    {a g : LineRawPoint→ℂ} (ha : ContDiff ℝ 1 a) (hsa : HasCompactSupport a)
    (hg : Continuous g) (hgB : ∀ p,‖g p‖≤M) :
    ‖(∫ p,a p*g p)-(∫ p,lineThetaWeight e σ k η ε flip a p*g p)‖≤
      M*(∫ p,lineBadWeight e σ k η ε flip a p) := by
  have hsaG : HasCompactSupport (lineThetaWeight e σ k η ε flip a) := hsa.mul_left
  have hG := (lineThetaWeight_smooth_dot e σ k η hε flip ha).continuous
  have hI:Integrable (fun p=>a p*g p) volume :=
    (ha.continuous.mul hg).integrable_of_hasCompactSupport hsa.mul_right
  have hJ:Integrable (fun p=>lineThetaWeight e σ k η ε flip a p*g p) volume :=
    (hG.mul hg).integrable_of_hasCompactSupport hsaG.mul_right
  rw [←integral_sub hI hJ]
  calc
    _≤∫ p,‖a p*g p-lineThetaWeight e σ k η ε flip a p*g p‖:=norm_integral_le_integral_norm _
    _≤∫ p,M*lineBadWeight e σ k η ε flip a p:=by
      apply integral_mono (hI.sub hJ).norm
        ((lineBadWeight_integrable_dot e σ k η hε flip ha.continuous hsa).const_mul M)
      intro p
      have ht:0≤1-safeThetaDot ε (lineFiberDet e σ k η flip p) :=
        sub_nonneg.mpr (safeTheta_bounds_dot hε _).2
      have hEq:a p*g p-lineThetaWeight e σ k η ε flip a p*g p=
          ((1-safeThetaDot ε (lineFiberDet e σ k η flip p):ℝ):ℂ)*(a p*g p) := by
        push_cast
        unfold lineThetaWeight
        ring
      simp only [Pi.sub_apply]
      rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,norm_mul]
      unfold lineBadWeight
      calc
        _≤(1-safeThetaDot ε (lineFiberDet e σ k η flip p))*(‖a p‖*M):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgB p) (norm_nonneg _)) ht
        _=_:=by ring
    _=_:=integral_const_mul M _

/-- Uniform actual small translation of the normalized four-word.
The shift condition is ‖h‖≤lam⁴¹. All constants are independent of
the dyadic scale, compactified axis parameter, and bounded smooth
test. The test may depend arbitrarily on the physical parameters. -/
theorem lineWord_translation_uniform_dot (e : ℝ) (he:e≠0) {r:ℝ} (hr:0<r) :
    ∃ η₀ lam₀ C : ℝ,0<η₀∧0<lam₀∧0≤C∧lam₀≤1∧η₀≤1∧
      ∀ σ k η : ℝ,σ∈Icc (0:ℝ) 1→k∈Icc (-(1/2:ℝ)) (1/2)→
      σ≠0→k≠0→η≠0→|η|≤η₀→∀ flip:Bool,
      ∀ lam:ℝ,0<lam→lam≤lam₀→∀ h:LineRawPoint,‖h‖≤lam^41→
      ∀ A M:ℝ,0≤A→0≤M→∀ a:LineRawPoint→ℂ,ContDiff ℝ 1 a→
        (∀ p,r<‖p‖→a p=0)→(∀ p,‖a p‖≤A)→
        (∀ p j,‖fderiv ℝ a p (Pi.single j 1)‖≤A)→
      ∀ f:LineRawPoint→ℂ,ContDiff ℝ 1 f→(∀ q,‖f q‖≤M)→
        ‖(∫ p,a p*lineMovingTest e σ k η flip h f 1 p)-
          (∫ p,a p*lineMovingTest e σ k η flip h f 0 p)‖≤C*A*M*lam := by
  obtain ⟨L,hL,hword⟩:=lineWord_bound_uniform_dot e r
  obtain ⟨ηg,hηg,hguard⟩:=lineTranslationGuard_uniform_dot e L
  obtain ⟨ηb,lamb,Cb,hηb,hlamb,hCb,hbad⟩:=lineWord_sublevel_uniform_dot e hr
  obtain ⟨B,hB,hcost⟩:=lineColumnWeight_integrated_cost_dot e r
  let η₀:=min 1 (min ηg ηb)
  let lam₀:=min 1 lamb
  let V:ℝ:=(volume (Metric.closedBall (0:LineRawPoint) r)).toReal
  let C:=4*V*(B^2+2*B)+2*(Cb+V)
  refine ⟨η₀,lam₀,C,lt_min one_pos (lt_min hηg hηb),lt_min one_pos hlamb,
    by positivity, min_le_left _ _,min_le_left _ _,?_⟩
  intro σ k η hσ hk hσn hkn hηn hη flip lam hlam hlamlam h hh A M hA hM a ha hs ha0 ha1 f hf hfB
  have hlam1:lam≤1:=hlamlam.trans (min_le_left _ _)
  have hη1:|η|≤1:=hη.trans (min_le_left _ _)
  have hhn:‖h‖≤1:=hh.trans (pow_le_one₀ hlam.le hlam1)
  have hc:1/4≤lineCubicScale σ :=
    (by norm_num : (1/4:ℝ)≤1/3).trans (lineCubicScale_lower_dot hσ.2)
  have hg (t:ℝ)(p:LineRawPoint)(hp:a p≠0):
      1/4<lineRightGuardScore e σ k η (lineSafeWord e σ k η flip p)
        (linePathTime t • h) := by
    have hp':‖p‖≤r:=le_of_not_gt (fun h=>hp (hs p h))
    have hn:‖linePathTime t • h‖≤L := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (linePathTime_bound_dot t) hhn (norm_nonneg _) (by norm_num)).trans
        (by simpa using hL)
    exact (hguard σ k hσ hk _ _ (hword flip σ k η hσ hk hη1 p hp') hn η
      (hη.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
  let ε:=lam^20
  have hε:0<ε:=pow_pos hlam _
  have hε1:ε≤1:=pow_le_one₀ hlam.le hlam1
  have hroot:Real.sqrt ε=lam^10:=by
    rw [show ε=(lam^10)^2 by dsimp [ε];ring,Real.sqrt_sq_eq_abs,abs_of_nonneg (pow_nonneg hlam.le _)]
  have hεsmall:ε≤lam:=by
    dsimp [ε]
    rw [show (20:ℕ)=19+1 by decide,pow_succ]
    exact mul_le_of_le_one_left hlam.le (pow_le_one₀ hlam.le hlam1)
  let F:=lineMovingTest e σ k η flip h f
  let I:=fun t=>∫ p,a p*F t p
  let J:=fun t=>∫ p,lineThetaWeight e σ k η ε flip a p*F t p
  let K:=4*V*A*(B^2+2*B)*‖h‖/ε^2
  let R:=∫ p,lineBadWeight e σ k η ε flip a p
  have hsa:=lineCompactSupport_of_ball_dot hs
  have hF:=lineMovingTest_smooth_dot e σ k η flip h hf
  have hFB(t:ℝ)(p:LineRawPoint):‖F t p‖≤M:=hfB _
  have hJ:‖J 1-J 0‖≤M*K:=by
    simpa only [one_mul] using compact_parameter_moving_translation_bound_dot
      (lineThetaWeight e σ k η ε flip a)
      (fun t j=>lineColumnWeight e σ k η ε flip h a t j)
      (fun j=>Pi.single j 1) F (lineThetaWeight_smooth_dot e σ k η hε flip ha)
      hsa.mul_left (fun t j=>lineColumnWeight_smooth_dot e σ k η hε flip h ha t j)
      (fun t j=>hsa.mul_right) hF
      (fun t p=>lineRegularizedMoving_identity_dot flip h a hf he hσn hkn hηn hc hε hg t p)
      hM zero_le_one hFB (fun t ht=>hcost A hA flip σ k η hσ hk hη1 h hhn a ha hs ha0 ha1 ε hε hε1 t ht)
  have hR(t:ℝ):‖I t-J t‖≤M*R:=lineGoodReplacement_bound_dot e σ k η hε hM flip
    ha hsa (hF.comp (contDiff_const.prodMk contDiff_id)).continuous (hFB t)
  have hbad' := hbad σ k hσ hk η (hη.trans ((min_le_right _ _).trans (min_le_right _ _)))
    flip lam hlam (hlamlam.trans (min_le_right _ _))
  have hR' : R≤A*(Cb+V)*lam := by
    have hhR:=lineBadWeight_bound_dot e σ k η hε hA flip ha.continuous hs ha0
    rw [hroot] at hhR
    calc
      R≤_:=hhR
      _≤A*(Cb*lam)+lam*A*V:=add_le_add (mul_le_mul_of_nonneg_left hbad' hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεsmall hA) (by positivity))
      _=_:=by ring
  have hK' : K≤4*V*A*(B^2+2*B)*lam := by
    dsimp [K,ε]
    have hh' : ‖h‖≤lam*(lam^20)^2 := by
      rw [←pow_mul,show 20*2=40 by decide,mul_comm lam,←pow_succ]
      exact hh
    apply (div_le_iff₀ (by positivity : 0<(lam^20)^2)).2
    calc
      _≤4*V*A*(B^2+2*B)*(lam*(lam^20)^2) :=
        mul_le_mul_of_nonneg_left hh' (by positivity)
      _=_:=by ring
  change ‖I 1-I 0‖≤_
  rw [show I 1-I 0=(I 1-J 1)+(J 1-J 0)+(J 0-I 0) by abel]
  calc
    _≤(‖I 1-J 1‖+‖J 1-J 0‖)+‖J 0-I 0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤M*R+M*K+M*R:= add_le_add (add_le_add (hR 1) hJ)
      (by rw [norm_sub_rev];exact hR 0)
    _≤M*(A*(Cb+V)*lam)+M*(4*V*A*(B^2+2*B)*lam)+M*(A*(Cb+V)*lam) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hR' hM) (mul_le_mul_of_nonneg_left hK' hM))
        (mul_le_mul_of_nonneg_left hR' hM)
    _=_:=by dsimp [C];ring

#print axioms lineWord_bound_uniform_dot
#print axioms lineCompactSupport_of_ball_dot
#print axioms lineBadWeight_integrable_dot
#print axioms lineBadWeight_bound_dot
#print axioms lineGoodReplacement_bound_dot
#print axioms lineWord_translation_uniform_dot
end Wigner.SupplementLine
end
