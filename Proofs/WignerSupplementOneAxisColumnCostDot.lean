module
public import WignerSupplementOneAxisNumeratorCostDot

@[expose] public section

/-! # Explicit ε⁻² integrated cost on the four-word support

Only the known scalar regularizer is differentiated. Both the
numerator and its true parameter derivative retain ‖h‖, uniformly
even at compactified parameter boundaries. A compact-support
integral costs only the finite volume of the normalized word ball. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal BigOperators

theorem lineThetaWeight_smooth_dot (e σ k η : ℝ) {ε : ℝ} (hε : 0<ε)
    (flip : Bool) {a : LineRawPoint→ℂ} (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (lineThetaWeight e σ k η ε flip a) := by
  exact (Complex.ofRealCLM.contDiff.comp ((safeTheta_contDiff_dot hε 1).comp
    ((lineFiberDet_smooth_dot e σ k η flip).of_le (by simp)))).mul ha

theorem lineColumnWeight_smooth_dot (e σ k η : ℝ) {ε : ℝ} (hε : 0<ε)
    (flip : Bool) (h : LineRawPoint) {a : LineRawPoint→ℂ} (ha : ContDiff ℝ 1 a)
    (t : ℝ) (j : Fin 4) :
    ContDiff ℝ 1 (lineColumnWeight e σ k η ε flip h a t j) := by
  have hD : ContDiff ℝ 1 (lineFiberDet e σ k η flip) :=
    (lineFiberDet_smooth_dot e σ k η flip).of_le (by simp)
  have hN : ContDiff ℝ 1 (fun p=>lineColumnNumerator e σ k η flip h t p j) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) j).contDiff.comp
      ((lineColumnNumerator_smooth_dot e σ k η flip h t).of_le (by simp))
  exact ha.mul (Complex.ofRealCLM.contDiff.comp
    (((safeRecip_contDiff_dot hε 1).comp hD).mul hN))

/-- One-dimensional exact differentiated column bound including a
complex weight; no norm estimate of the test derivative is used. -/
theorem lineRegularized_scalar_product_bound_dot
    {ε B A H t : ℝ} (hε : 0<ε) (hε1 : ε≤1) (hB : 1≤B)
    (hA : 0≤A) (hH : 0≤H)
    {a : ℝ→ℂ} {D N : ℝ→ℝ} {a' : ℂ} {D' N' : ℝ}
    (ha : HasDerivAt a a' t) (hD : HasDerivAt D D' t) (hN : HasDerivAt N N' t)
    (ha0 : ‖a t‖≤A) (ha1 : ‖a'‖≤A)
    (hd : |D'|≤B) (hn0 : |N t|≤B*H) (hn1 : |N'|≤B*H) :
    ‖deriv (fun s=>a s*((safeRecipDot ε (D s)*N s:ℝ):ℂ)) t‖≤
      A*(B^2+2*B)*H/ε^2 := by
  let q := fun s=>safeRecipDot ε (D s)*N s
  have hQ := safeRecip_product_derivative_dot hε hD hN
  have hq := safeRecip_product_derivative_bound_dot hε hD hN
  have hC : HasDerivAt (fun s=>(q s:ℂ)) ((deriv q t:ℝ):ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hQ.differentiableAt.hasDerivAt
  have hP := ha.fun_mul hC
  have hE : 0<ε^2 := by positivity
  have hE' : ε^2≤ε := by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hi : 1/ε≤1/ε^2 :=
    one_div_le_one_div_of_le hE hE'
  have hq0 : |q t|≤(1/ε^2)*(B*H) := by
    unfold q
    rw [abs_mul]
    exact mul_le_mul ((safeRecip_abs_le_dot hε _).trans hi) hn0 (abs_nonneg _) (by positivity)
  have hq1 : |deriv q t|≤(1/ε^2)*B*(B*H)+(1/ε^2)*(B*H) := by
    apply hq.trans
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hn0 (abs_nonneg _) (by positivity))
      (mul_le_mul hi hn1 (abs_nonneg _) (by positivity))
  rw [hP.deriv]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤A*((1/ε^2)*(B*H))+A*((1/ε^2)*B*(B*H)+(1/ε^2)*(B*H)) :=
      add_le_add (mul_le_mul ha1 hq0 (abs_nonneg _) hA)
        (mul_le_mul ha0 hq1 (abs_nonneg _) hA)
    _=A*(B^2+2*B)*H/ε^2 := by ring

theorem lineColumnWeight_direction_bound_dot
    (e σ k η : ℝ) {ε B A : ℝ} (hε : 0<ε) (hε1:ε≤1)
    (hB:1≤B) (hA:0≤A) (flip:Bool) (h:LineRawPoint)
    {a:LineRawPoint→ℂ} (ha:ContDiff ℝ 1 a)
    (t:ℝ) (j:Fin 4) (p:LineRawPoint)
    (ha0:‖a p‖≤A) (ha1:‖fderiv ℝ a p (Pi.single j 1)‖≤A)
    (hN0:‖lineColumnNumerator e σ k η flip h t p‖≤B*‖h‖)
    (hN1:‖fderiv ℝ (lineColumnNumerator e σ k η flip h t) p (Pi.single j 1)‖≤B*‖h‖)
    (hD:‖fderiv ℝ (lineFiberDet e σ k η flip) p (Pi.single j 1)‖≤B) :
    ‖fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p (Pi.single j 1)‖≤
      A*(B^2+2*B)*‖h‖/ε^2 := by
  let v : LineRawPoint:=Pi.single j 1
  let l:=fun y:ℝ=>p+y • v
  have hl : HasDerivAt l v 0 := by
    convert ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p using 1 <;> simp [l]
  have hl0:l 0=p:=by simp [l]
  have haa := (ha.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
  have hdd := ((lineFiberDet_smooth_dot e σ k η flip).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
  have hnn := ((lineColumnNumerator_smooth_dot e σ k η flip h t).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
  let proj := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) j
  have hnn' := proj.hasFDerivAt.comp_hasDerivAt 0 hnn
  have hP := ((lineColumnWeight_smooth_dot e σ k η hε flip h ha t j).differentiable
    (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl0.symm
  change ‖fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p v‖ ≤ _
  rw [←hP.deriv]
  apply lineRegularized_scalar_product_bound_dot hε hε1 hB hA (norm_nonneg h)
    haa hdd hnn'
  · simpa only [Function.comp_apply,hl0] using ha0
  · exact ha1
  · simpa [Real.norm_eq_abs] using hD
  · simp only [Function.comp_apply,hl0]
    exact (norm_le_pi_norm _ _).trans hN0
  · exact (norm_le_pi_norm _ _).trans hN1

theorem lineColumnWeight_zero_off_dot (e σ k η ε : ℝ) (flip : Bool) (h : LineRawPoint)
    {a : LineRawPoint→ℂ} {r : ℝ}
    (hs : ∀ p, r<‖p‖→a p=0) (t : ℝ) (j : Fin 4) {p : LineRawPoint}
    (hp : r<‖p‖) :
    fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p=0 := by
  have hlocal : (lineColumnWeight e σ k η ε flip h a t j)=ᶠ[𝓝 p] (fun _=>0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hp)] with q hq
    simp [lineColumnWeight,hs q hq]
  rw [hlocal.fderiv_eq]
  simp

theorem lineColumnWeight_integrated_cost_dot (e r : ℝ) :
    ∃ B : ℝ, 1≤B ∧ ∀ A : ℝ, 0≤A →
    ∀ flip : Bool, ∀ σ k η : ℝ, σ∈Icc (0:ℝ) 1→k∈Icc (-(1/2:ℝ)) (1/2)→
      |η|≤1→∀ h : LineRawPoint,‖h‖≤1→
    ∀ a : LineRawPoint→ℂ,ContDiff ℝ 1 a→
      (∀ p,r<‖p‖→a p=0)→
      (∀ p,‖a p‖≤A)→(∀ p j,‖fderiv ℝ a p (Pi.single j 1)‖≤A)→
    ∀ ε:ℝ,0<ε→ε≤1→∀ t∈Icc (0:ℝ) 1,
      ∑ j:Fin 4,∫ p,‖fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p (Pi.single j 1)‖
      ≤ 4*(volume (Metric.closedBall (0:LineRawPoint) r)).toReal*
        A*(B^2+2*B)*‖h‖/ε^2 := by
  obtain ⟨B,hB,hU⟩:=lineNumerator_cost_uniform_dot e r
  refine ⟨B,hB,?_⟩
  intro A hA flip σ k η hσ hk hη h hh a ha hs ha0 ha1 ε hε hε1 t ht
  let K:=Metric.closedBall (0:LineRawPoint) r
  let C:=A*(B^2+2*B)*‖h‖/ε^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  have hb (j:Fin 4) (p:LineRawPoint) :
      ‖fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p (Pi.single j 1)‖ ≤
        K.indicator (fun _=>C) p := by
    by_cases hp:p∈K
    · rw [Set.indicator_of_mem hp]
      have hq : (σ,k,η,t,p,h)∈lineCostWindow r :=
        ⟨hσ,hk,abs_le.mp hη,ht,hp,by simpa [Metric.mem_closedBall,dist_zero_right] using hh⟩
      obtain ⟨hN0,hN1,hD⟩:=hU flip σ k η t p h hq j
      exact lineColumnWeight_direction_bound_dot e σ k η hε hε1 hB hA flip h ha t j p
        (ha0 p) (ha1 p j) hN0 hN1 hD
    · rw [Set.indicator_of_notMem hp,
        lineColumnWeight_zero_off_dot e σ k η ε flip h hs t j
          (by simpa [K,Metric.mem_closedBall,dist_zero_right,not_le] using hp)]
      simp
  have hIK : Integrable (K.indicator (fun _ : LineRawPoint=>C)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hI (j:Fin 4) :
      Integrable (fun p=>‖fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p (Pi.single j 1)‖) volume := by
    have hc := (lineColumnWeight_smooth_dot e σ k η hε flip h ha t j).continuous_fderiv (by norm_num)
    have hF : Continuous (fun p=>fderiv ℝ (lineColumnWeight e σ k η ε flip h a t j) p (Pi.single j 1)) :=
      hc.clm_apply continuous_const
    exact hIK.mono' hF.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)];exact hb j p)
  calc
    _≤∑ j:Fin 4,∫ p,K.indicator (fun _=>C) p :=
      Finset.sum_le_sum (fun j _=>integral_mono (hI j) hIK (hb j))
    _=4*(volume K).toReal*C := by
      rw [integral_indicator hK.measurableSet,integral_const]
      simp [Measure.real,smul_eq_mul,mul_assoc]
    _=_ := by dsimp [K,C];ring

#print axioms lineThetaWeight_smooth_dot
#print axioms lineColumnWeight_smooth_dot
#print axioms lineRegularized_scalar_product_bound_dot
#print axioms lineColumnWeight_direction_bound_dot
#print axioms lineColumnWeight_zero_off_dot
#print axioms lineColumnWeight_integrated_cost_dot
end Wigner.SupplementLine
end
