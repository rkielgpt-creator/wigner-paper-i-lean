module
public import WignerSteinStreetActualMinorPureDirectionDot
public import WignerSteinStreetFiniteTypeSublevelDot
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
/-! Actual multidimensional determinant sublevel via translation
averaging and Tonelli. No coordinate chart inverse, linear change
of parameter variables, or measure Jacobian is needed. The small
bad set is translated by tv for t in a fixed interval; every
translated indicator has the SAME measure by additive Haar
invariance. Tonelli applies the proved one-dimensional finite-type
bound along the actual chosen pure direction. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
local instance realPlaneHaar : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure (ℝ×ℝ)) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  infer_instance
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator ENNReal BigOperators ContDiff

section Ambient
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume:Measure E)]

def ambientSublevelDot (f:E→ℝ) (r A:ℝ) : Set E :=
  Metric.closedBall 0 r ∩ {p | |f p|≤A}

/-- Exact translated indicator mass on the enlarged parameter ball.
Its support proof is the only use of the direction norm bound. -/
theorem sublevel_translate_indicator_dot (S:Set E) (hS:MeasurableSet S)
    {r:ℝ} (hr:0<r) (hSub:S⊆Metric.closedBall 0 r) (v:E) (hv:‖v‖≤1)
    (t:ℝ) (ht:t∈Set.Icc (-r) r) :
    (∫⁻ p in Metric.closedBall (0:E) (2*r),
      S.indicator (fun _=>(1:ℝ≥0∞)) (p+t•v))=volume S := by
  let U:=(fun p:E=>p+t•v) ⁻¹' S
  have hM:Measurable (fun p:E=>p+t•v):=by fun_prop
  have hU:MeasurableSet U:=hM hS
  have hUB:U⊆Metric.closedBall (0:E) (2*r):=by
    intro p hp
    have hP:‖p+t•v‖≤r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hSub hp
    have ht':|t|≤r:=abs_le.mpr ht
    have hV:‖t•v‖≤r:=by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ht'
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      ‖p‖=‖(p+t•v)-t•v‖:=by rw [add_sub_cancel_right]
      _≤‖p+t•v‖+‖t•v‖:=norm_sub_le _ _
      _≤2*r:=by linarith
  have he:(fun p:E=>S.indicator (fun _=>(1:ℝ≥0∞)) (p+t•v))=
      U.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext p
    by_cases hp:p+t•v∈S <;> simp [U,hp]
  rw [he,lintegral_indicator_const hU 1,one_mul,Measure.restrict_apply hU,Set.inter_eq_left.mpr hUB]
  rw [←Measure.map_apply hM hS,map_add_right_eq_self volume (t•v)]

/-- A uniform pure derivative lower on a whole ball implies the
actual volume bound for the determinant sublevel on a smaller
ball, via Euclidean translation averaging. This form keeps the
geometric separation parameter Δ used by finiteType_sublevel_bound. -/
theorem ambient_finiteType_sublevel_dot (f:E→ℝ) (hf:ContDiff ℝ ∞ f)
    {r Δ A c:ℝ} (hr:0<r) (hΔ:0<Δ) (hA:0≤A)
    (v:E) (hv:‖v‖≤1) (n:ℕ)
    (hder:∀ p:E,‖p‖≤3*r→c≤|iteratedFDeriv ℝ n f p (fun _=>v)|)
    (hsmall:(2/Δ)^n*A<c) :
    (volume (ambientSublevelDot f r A)).toReal ≤
      (volume (Metric.closedBall (0:E) (2*r))).toReal*((2^n:ℕ)*(2*Δ))/(2*r) := by
  let I:=Set.Icc (-r) r
  let B:=Metric.closedBall (0:E) (2*r)
  let S:=ambientSublevelDot f r A
  have hSm:MeasurableSet S:=
    measurableSet_closedBall.inter (isClosed_le hf.continuous.abs continuous_const).measurableSet
  have hSsub:S⊆Metric.closedBall 0 r:=Set.inter_subset_left
  let W:=fun (p:E) (t:ℝ)=>S.indicator (fun _=>(1:ℝ≥0∞)) (p+t•v)
  have hW:Measurable (Function.uncurry W):=
    (measurable_const.indicator hSm).comp (by fun_prop)
  have hRow(t:ℝ)(ht:t∈I) : (∫⁻ p in B,W p t)=volume S:=
    sublevel_translate_indicator_dot S hSm hr hSsub v hv t ht
  have hCol(p:E)(hp:p∈B) : (∫⁻ t in I,W p t)≤ENNReal.ofReal ((2^n:ℕ)*(2*Δ)) := by
    let g:=fun t:ℝ=>f (p+t•v)
    have hg:ContDiff ℝ ∞ g:=hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hd(t:ℝ)(ht:t∈I):c≤|iteratedDeriv n g t|:=by
      have hn:‖p+t•v‖≤3*r:=by
        have hp':‖p‖≤2*r:=by simpa [B,Metric.mem_closedBall,dist_zero_right] using hp
        calc
          _≤‖p‖+‖t•v‖:=norm_add_le _ _
          _≤3*r:=by
            rw [norm_smul,Real.norm_eq_abs]
            have ht' := abs_le.mpr ht
            nlinarith [mul_le_of_le_one_right (abs_nonneg t) hv]
      change c≤|iteratedDeriv n (fun t=>f (p+t•v)) t|
      rw [line_iteratedDeriv_ordered_dot f hf,orderedDirectionJet_iteratedFDeriv_dot f hf]
      simp only [List.get_eq_getElem, List.getElem_replicate]
      exact (show (List.replicate n v).length=n by simp).symm ▸ hder _ hn
    have hLine:=finiteType_sublevel_bound hg n hΔ hA hd hsmall
    let U:={t:ℝ | |g t|≤A}
    have hUm:MeasurableSet U:=(isClosed_le hg.continuous.abs continuous_const).measurableSet
    calc
      _ ≤∫⁻ t in I,U.indicator (fun _=>(1:ℝ≥0∞)) t:=by
        apply lintegral_mono
        intro t
        by_cases ht:p+t•v∈S
        · have ht':t∈U:=ht.2
          simp [W,ht,ht']
        · simp [W,ht]
      _ = volume {t:ℝ|t∈I∧|g t|≤A}:=by
        rw [lintegral_indicator_const hUm 1,one_mul,Measure.restrict_apply hUm]
        congr 1
        ext t
        simp [U,and_comm]
      _ ≤ _:=hLine
  have hmul:volume S*volume I≤volume B*ENNReal.ofReal ((2^n:ℕ)*(2*Δ)):=by
    calc
      _ = ∫⁻ t in I,volume S:=by simp [lintegral_const,Measure.restrict_apply_univ]
      _ = ∫⁻ t in I,∫⁻ p in B,W p t:=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hRow t ht).symm
      _ = ∫⁻ p in B,∫⁻ t in I,W p t:=
        (lintegral_lintegral_swap (μ:=volume.restrict B) (ν:=volume.restrict I) hW.aemeasurable).symm
      _ ≤ ∫⁻ p in B,ENNReal.ofReal ((2^n:ℕ)*(2*Δ)):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
        exact hCol p hp
      _ = _:=by simp [lintegral_const,Measure.restrict_apply_univ,mul_comm]
  have hBfin:volume B≠⊤:=(isCompact_closedBall _ _).measure_ne_top
  have hSfin:volume S≠⊤:=ne_top_of_le_ne_top (isCompact_closedBall (0:E) r).measure_ne_top
    (measure_mono hSsub)
  have hI:volume I=ENNReal.ofReal (2*r):=by
    rw [Real.volume_Icc,show r-(-r)=2*r by ring]
  have hreal:=ENNReal.toReal_mono (ENNReal.mul_ne_top hBfin ENNReal.ofReal_ne_top) hmul
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,hI,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hreal
  exact (le_div_iff₀ (by positivity : 0<2*r)).2 hreal

end Ambient

/-- A purely geometric dyadic power choice: no fractional-power
implementation is needed. For lam≤1 and n≤10, Δ=A₀ lam and threshold
lam¹⁰ yield the elementary separated-sample contradiction with
the common positive finite-type derivative bound. -/
theorem finiteType_power_choice_dot {c lam:ℝ} (hc:0<c)
    (hlam:0<lam) (hlam1:lam≤1) (hlamc:lam≤c/2) {n:ℕ} (hn:n≤10) :
    (2/((2+2/c)*lam))^n*lam^10<c := by
  let a:=2+2/c
  have ha:0<a:=by dsimp [a];positivity
  have ha1:2/a≤1:= (div_le_iff₀ ha).2 (by
    dsimp [a];linarith [div_pos (by norm_num:0<(2:ℝ)) hc])
  have haC:2/a<c:=by
    apply (div_lt_iff₀ ha).2
    rw [show c*a=2*c+2 by dsimp [a];field_simp]
    linarith
  have h2:0≤2/a:=by positivity
  by_cases h0:n=0
  · subst n
    rw [pow_zero,one_mul]
    exact (pow_le_of_le_one hlam.le hlam1 (by decide : (10:ℕ)≠0)).trans_lt (by linarith)
  · have hnpos:1≤n:=Nat.one_le_iff_ne_zero.mpr h0
    have heq:(2/(a*lam))^n*lam^10=(2/a)^n*lam^(10-n):=by
      calc
        _ = ((2/a)/lam)^n*(lam^n*lam^(10-n)):=by
          rw [div_mul_eq_div_div,←pow_add,show n+(10-n)=10 by omega]
        _ = _:=by rw [div_pow];field_simp [hlam.ne']
    change (2/(a*lam))^n*lam^10<c
    rw [heq]
    exact (mul_le_of_le_one_right (pow_nonneg h2 _) (pow_le_one₀ hlam.le hlam1)).trans_lt
      ((pow_le_of_le_one h2 ha1 h0).trans_lt haC)

/-- Actual uniform determinant sublevel with lam¹⁰ threshold and
O(lam) bad volume, in one fixed smaller parameter cube. -/
theorem actualFullMinor_uniform_sublevel_dot (e:ℝ) :
    ∃ r lam₀ C:ℝ,0<r∧r≤1∧0<lam₀∧0≤C∧∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ∀ lam:ℝ,0<lam→lam≤lam₀→
      (volume (ambientSublevelDot
          (fun p=>(actualFullMinorDot e δj ηj δk ηk pick p).det) r (lam^10))).toReal≤C*lam := by
  obtain ⟨c,ρ,hc,hρ,hρ1,h⟩:=actualFullMinor_uniform_pure_direction_dot e
  let r:=ρ/4
  let lam₀:=min 1 (c/2)
  let a:=2+2/c
  let C:ℝ:=(volume (Metric.closedBall (0:FullParam) (2*r))).toReal*1024*(2*a)/(2*r)
  have hr:0<r:=by dsimp [r];positivity
  have ha:0<a:=by dsimp [a];positivity
  refine ⟨r,lam₀,C,hr,by dsimp [r];linarith,lt_min one_pos (by positivity),by positivity,?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn lam hlam hlam₀
  obtain ⟨n,v,hn10,hv,hvu,hder⟩:=h δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  have hL:=finiteType_power_choice_dot hc hlam (hlam₀.trans (min_le_left _ _))
    (hlam₀.trans (min_le_right _ _)) hn10
  have hf:=det_smooth_of_matrix (actualFullMinor_contDiff_dot e δj ηj δk ηk pick)
  have hSub:=ambient_finiteType_sublevel_dot _ hf hr (mul_pos ha hlam)
    (pow_nonneg hlam.le _) v hv n
      (fun p hp=>hder p (hp.trans (by dsimp [r];linarith))) hL
  apply hSub.trans
  have hn2:(2^n:ℕ)≤1024:=(Nat.pow_le_pow_right (by decide : 0<2) hn10).trans (by decide)
  dsimp [C]
  calc
    _≤(volume (Metric.closedBall (0:FullParam) (2*r))).toReal*(1024*(2*(a*lam)))/(2*r):=by
      gcongr
      exact_mod_cast hn2
    _ = _:=by ring

#print axioms sublevel_translate_indicator_dot
#print axioms ambient_finiteType_sublevel_dot
#print axioms finiteType_power_choice_dot
#print axioms actualFullMinor_uniform_sublevel_dot
end WignerPaperISteinStreet
