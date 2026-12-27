module
public import OvalAngularDerivative

@[expose] public section

/-! The joint derivative jump from symmetric radial offsets. Freeze the
slope ratio at the limiting point and subtract the winding integral.
The residual uses the ordinary totalized derivative everywhere. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {a l U C : ℝ} {L N : ℝ≥0}

private def angularSymmetricKernel (s : ℝ → ℝ) (θ d t : ℝ) : ℂ :=
  (radialMomentCurve s t - angularOffset s θ d (-1))⁻¹ -
    (radialMomentCurve s t - angularOffset s θ d 1)⁻¹

private theorem angular_symmetric_zero_limit (hL : LipschitzWith L s)
    (hp : Function.Periodic s (2*π)) (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U)
    (hd : ∀ᵐ t, DifferentiableAt ℝ s t) {g : ℝ → ℂ}
    (hg : Measurable g) (hC : ∀ t, ‖g t‖ ≤ C) (ha : Tendsto g (𝓝 a) (𝓝 0)) :
    Tendsto (fun p : ℝ × ℝ => ∫ t in p.1-π..p.1+π, g t * angularSymmetricKernel s p.1 p.2 t)
      (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 0) := by
  let F := 𝓝 a ×ˢ 𝓝[>] (0:ℝ)
  let v := radialMomentCurve s
  have hv : Continuous v := by
    have := hL.continuous
    unfold v radialMomentCurve
    fun_prop
  have ht : Tendsto Prod.fst F (𝓝 a) := tendsto_fst
  have hd' : Tendsto Prod.snd F (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hgood : ∀ᶠ p in F, 0 < p.2 ∧ p.2 < ‖v p.1‖ := by
    have hpos := radialMomentCurve_norm_pos (fun t => hl.trans_le (hb t).1) a
    exact (tendsto_snd.eventually self_mem_nhdsWithin).and
      (hd'.eventually_lt ((hv.norm.tendsto a).comp ht) hpos)
  obtain ⟨B,hB,hK⟩ := angular_kernel_difference hL hp hl hb hd
  obtain ⟨hi,hb'⟩ := hK (-1) 1 (by norm_num) (by norm_num)
  let W := fun x : ℝ => |-1-1| * B^2 / (1+x^2)
  have hw (x) : 0 ≤ W x := by unfold W; positivity
  let T := fun (p : ℝ × ℝ) (x : ℝ) => p.1 + p.2*x
  let J := fun (p : ℝ × ℝ) => Ioc (-π/p.2) (π/p.2)
  let G := fun (p : ℝ × ℝ) => (J p).indicator (fun x =>
    g (T p x) * ((p.2:ℂ) * angularSymmetricKernel s p.1 p.2 (T p x)))
  have hm (p : ℝ × ℝ) : Measurable (G p) := by
    have ht' : Continuous (T p) := by unfold T; fun_prop
    apply Measurable.indicator _ measurableSet_Ioc
    exact (hg.comp ht'.measurable).mul
      (((((hv.comp ht').measurable.sub_const _).inv).sub
        (((hv.comp ht').measurable.sub_const _).inv)).const_mul _)
  have hbound : ∀ᶠ p in F, ∀ x, ‖G p x‖ ≤ ‖g (T p x)‖ * W x := by
    filter_upwards [hgood] with p hp'
    obtain ⟨hd0,hd1⟩ := hp'
    intro x
    unfold G
    by_cases hx : x ∈ J p
    · rw [indicator_of_mem hx,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hdx : |p.2*x| ≤ π := by
        rw [abs_le,mul_comm]
        exact ⟨((div_lt_iff₀ hd0).mp hx.1).le,(le_div_iff₀ hd0).mp hx.2⟩
      exact hb' p.1 p.2 x hd0 hdx (by rw [neg_one_mul,← sub_eq_add_neg]; exact sub_nonneg.mpr hd1.le)
        (by positivity)
    · rw [indicator_of_notMem hx,norm_zero]
      exact mul_nonneg (norm_nonneg _) (hw _)
  have hlim : Tendsto (fun p => ∫ x, G p x) F (𝓝 (∫ _ : ℝ, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * W x)
      (Eventually.of_forall (fun p => (hm p).aestronglyMeasurable)) ?_ (hi.const_mul C) ?_
    · filter_upwards [hbound] with p hb''
      exact Eventually.of_forall (fun x => (hb'' x).trans
        (mul_le_mul_of_nonneg_right (hC _) (hw x)))
    · filter_upwards with x
      have hx : Tendsto (fun p => T p x) F (𝓝 a) := by
        simpa only [zero_mul,add_zero] using ht.add (hd'.mul_const x)
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hbound.mono (fun _ h => h x)) ?_
      simpa only [Function.comp_apply,norm_zero,zero_mul] using (ha.comp hx).norm.mul_const (W x)
  rw [integral_zero] at hlim
  apply hlim.congr'
  filter_upwards [hgood] with p hp'
  have hd0 := hp'.1
  let H := fun t => g t * angularSymmetricKernel s p.1 p.2 t
  have he (x) : g (T p x) * ((p.2:ℂ) * angularSymmetricKernel s p.1 p.2 (T p x)) =
      (p.2:ℂ) * H (p.1+p.2*x) := by unfold H T; ring
  unfold G J
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le
    (div_le_div_of_nonneg_right (neg_le_self pi_pos.le) hd0.le)]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun x => H (p.1+x)) hd0.ne',mul_div_cancel₀ _ hd0.ne',mul_div_cancel₀ _ hd0.ne',
    Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd0.ne'),
    intervalIntegral.integral_comp_add_left H,← sub_eq_add_neg]

variable {v f : ℝ → ℂ} {M : ℝ≥0}

/-- Subtract the constant ratio times the winding integral before
comparing the two radii. The resulting density is globally bounded. -/
private theorem angular_deriv_winding (hv : LipschitzWith M v)
    (hp : Function.Periodic v (2*π)) (hdv : ∀ᵐ t, DifferentiableAt ℝ v t)
    (hf : LipschitzWith N f) (hq : Function.Periodic f (2*π))
    (hdf : ∀ᵐ t, DifferentiableAt ℝ f t) {w : ℂ} (hw : w ∉ range v) (Q : ℂ) (θ : ℝ) :
    deriv (angularCauchy v f) w - Q * angularCauchy v (fun _ => 1) w =
      (2*π*Complex.I)⁻¹ * ∫ t in θ-π..θ+π, (deriv f t - Q * deriv v t) / (v t - w) := by
  have hp' : Function.Periodic (fun t => (deriv f t - Q * deriv v t) / (v t - w)) (2*π) := by
    intro t
    dsimp only
    rw [← deriv_comp_add_const, hq.funext,← deriv_comp_add_const v, hp.funext, hp t]
  have he := hp'.intervalIntegral_add_eq (θ-π) (-π)
  rw [show θ-π+2*π = θ+π by ring, show -π+2*π = π by ring] at he
  have hi {p : ℝ → ℂ} {P : ℝ≥0} (hP : LipschitzWith P p) :
      IntervalIntegrable (fun t => deriv p t / (v t - w)) volume (-π) π := by
    have hi' : IntervalIntegrable (deriv p) volume (-π) π :=
      (intervalIntegrable_const (c := (P:ℝ))).mono_fun' (measurable_deriv p).aestronglyMeasurable
        (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hP))
    have hc : Continuous (fun t => (v t - w)⁻¹) :=
      (hv.continuous.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (fun h => hw ⟨t,h⟩))
    simpa only [div_eq_mul_inv] using hi'.mul_continuousOn hc.continuousOn
  rw [he,angularCauchy_deriv hv hp hdv hf hq (measurable_deriv f)
    (hdf.mono (fun _ h => h.hasDerivAt)) hw]
  simp only [angularCauchy,one_mul,sub_div,mul_div_assoc]
  rw [intervalIntegral.integral_sub (hi hf) ((hi hv).const_mul Q),intervalIntegral.integral_const_mul]
  ring

/-- Joint limit as the angle tends to a and the positive offset to zero.
No relation between the two rates of approach is assumed. -/
theorem angularCauchy_deriv_symmetric_limit (hL : LipschitzWith L s)
    (hp : Function.Periodic s (2*π)) (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U)
    (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hf : LipschitzWith N f) (hq : Function.Periodic f (2*π))
    (hdf : ∀ᵐ t, DifferentiableAt ℝ f t)
    (hfv : ContinuousAt (deriv f) a) (hvv : ContinuousAt (deriv (radialMomentCurve s)) a)
    (hne : deriv (radialMomentCurve s) a ≠ 0) :
    let A := angularCauchy (radialMomentCurve s) f
    Tendsto (fun p : ℝ × ℝ => deriv A (angularOffset s p.1 p.2 (-1)) -
      deriv A (angularOffset s p.1 p.2 1)) (𝓝 a ×ˢ 𝓝[>] 0)
      (𝓝 (deriv f a / deriv (radialMomentCurve s) a)) := by
  let v := radialMomentCurve s
  let A := angularCauchy v f
  let Q := deriv f a / deriv v a
  let g := fun t => deriv f t - Q * deriv v t
  obtain ⟨⟨M,hM⟩,hdM⟩ := radialMomentCurve_regular hL hl hb hd
  have hP := radialMomentCurve_periodic hp
  have hg : Measurable g := (measurable_deriv f).sub ((measurable_deriv v).const_mul Q)
  have hC (t) : ‖g t‖ ≤ N + ‖Q‖ * M := by
    refine (norm_sub_le _ _).trans (add_le_add (norm_deriv_le_of_lipschitz hf) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hM) (norm_nonneg _)
  have ha : Tendsto g (𝓝 a) (𝓝 0) := by
    have he : deriv f a - Q * deriv v a = 0 := by
      unfold Q
      rw [div_mul_cancel₀ _ hne,sub_self]
    rw [← he]
    exact hfv.tendsto.sub (hvv.tendsto.const_mul Q)
  have hlim := ((angular_symmetric_zero_limit hL hp hl hb hd hg hC ha).const_mul
    (2*π*Complex.I)⁻¹).add_const Q
  rw [mul_zero,zero_add] at hlim
  apply hlim.congr'
  have ht : Tendsto Prod.fst (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) (𝓝 a) := tendsto_fst
  have hd' : Tendsto Prod.snd (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpos := radialMomentCurve_norm_pos (fun t => hl.trans_le (hb t).1) a
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
    hd'.eventually_lt ((hM.continuous.norm.tendsto a).comp ht) hpos] with p hd0 hd1
  obtain ⟨θ,d⟩ := p
  change 0 < d at hd0
  change d < ‖v θ‖ at hd1
  have hminus : 0 < ‖v θ‖ + -1*d := by linarith
  have hmi : ‖v θ‖ + -1*d < ‖v θ‖ := by linarith
  have hpl : ‖v θ‖ < ‖v θ‖ + 1*d := by linarith
  have hm : angularOffset s θ d (-1) ∉ range v :=
    fun h => hmi.ne ((radialMomentCurve_ray hp θ hminus).mp h)
  have hpln : angularOffset s θ d 1 ∉ range v :=
    fun h => hpl.ne' ((radialMomentCurve_ray hp θ (hminus.trans (hmi.trans hpl))).mp h)
  have hi {w : ℂ} (hw : w ∉ range v) :
      IntervalIntegrable (fun t => g t / (v t - w)) volume (θ-π) (θ+π) := by
    have hi' : IntervalIntegrable g volume (θ-π) (θ+π) :=
      (intervalIntegrable_const (c := (N:ℝ) + ‖Q‖ * M)).mono_fun' hg.aestronglyMeasurable
        (Eventually.of_forall hC)
    have hc : Continuous (fun t => (v t - w)⁻¹) :=
      (hM.continuous.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (fun h => hw ⟨t,h⟩))
    simpa only [div_eq_mul_inv] using hi'.mul_continuousOn hc.continuousOn
  have hm' := angular_deriv_winding hM hP hdM hf hq hdf hm Q θ
  have hp' := angular_deriv_winding hM hP hdM hf hq hdf hpln Q θ
  rw [angularOffset,angularCauchy_one_inner hL hp hl hb hd θ hminus.le hmi] at hm'
  rw [angularOffset,angularCauchy_one_outer hL hp hl hb hd θ hpl] at hp'
  have he (t) : g t * angularSymmetricKernel s θ d t =
      g t / (v t - angularOffset s θ d (-1)) - g t / (v t - angularOffset s θ d 1) := by
    unfold angularSymmetricKernel v
    rw [mul_sub,div_eq_mul_inv,div_eq_mul_inv]
  change (2*π*Complex.I)⁻¹ * (∫ t in θ-π..θ+π, g t * angularSymmetricKernel s θ d t) + Q =
    deriv A (angularOffset s θ d (-1)) - deriv A (angularOffset s θ d 1)
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hi hm) (hi hpln), mul_sub]
  unfold A g v angularOffset
  rw [← hm',← hp']
  ring

#print axioms angularCauchy_deriv_symmetric_limit

/-- A joint angular and inward-offset limit controls every interior approach.
The separation bound is applied with the evaluating ray at the interior
point and the contour parameter fixed at a. -/
theorem angularInterior_tendsto_of_offset (hL : LipschitzWith L s)
    (hp : Function.Periodic s (2*π)) (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U)
    (hd : ∀ᵐ t, DifferentiableAt ℝ s t) {G : ℂ → ℂ} {Q : ℂ}
    (hG : Tendsto (fun p : ℝ × ℝ => G (angularOffset s p.1 p.2 (-1)))
      (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 Q)) :
    Tendsto G (𝓝[angularInterior s] (radialMomentCurve s a)) (𝓝 Q) := by
  obtain ⟨B,hB,hsep⟩ := radialMomentCurve_separation hL hp hl hb hd
  let v := radialMomentCurve s
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u,hu,j,hj,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp hG ε hε)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hj
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (v a) (div_pos (lt_min hr hδ) hB))] with w hw hw'
  obtain ⟨t,R,hR,hR',he⟩ := hw
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) t (a-π)
  let θ := t - n • (2*π)
  have hθ : |a-θ| ≤ π := by
    change θ ∈ Ico (a-π) (a-π + 2*π) at hn
    rw [abs_le]
    constructor <;> linarith [hn.1,hn.2]
  have he' : circleMap 0 R θ = w := ((periodic_circleMap 0 R).sub_zsmul_eq n).trans he
  have hθ' : R < ‖v θ‖ := by
    unfold v θ
    rw [(radialMomentCurve_periodic hp).sub_zsmul_eq]
    exact hR'
  let d := ‖v θ‖ - R
  have hd0 : 0 < d := sub_pos.mpr hθ'
  have hsep' := hsep θ a R hθ hR
  rw [he',abs_sub_comm R,abs_of_pos hd0] at hsep'
  have hbd := (lt_div_iff₀ hB).mp (Metric.mem_ball.mp hw')
  rw [dist_comm,dist_eq_norm,mul_comm] at hbd
  have hlt : |a-θ| + d < min r δ := hsep'.trans_lt hbd
  have h₁ : u θ := hr' (Metric.mem_ball.mpr (by
    rw [Real.dist_eq,abs_sub_comm]
    exact (lt_add_of_pos_right _ hd0).trans (lt_min_iff.mp hlt).1))
  have h₂ : j d := hδ' ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hd0]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (lt_min_iff.mp hlt).2),hd0⟩
  have hw'' : angularOffset s θ d (-1) = w := by
    unfold angularOffset
    rw [neg_one_mul,← sub_eq_add_neg,show ‖radialMomentCurve s θ‖ - d = R from sub_sub_cancel _ _,he']
  have hh : dist (G (angularOffset s θ d (-1))) Q < ε := h h₁ h₂
  rwa [hw''] at hh

private theorem angularOffset_tendsto (hL : LipschitzWith L s) (a b : ℝ) :
    Tendsto (fun p : ℝ × ℝ => angularOffset s p.1 p.2 b)
      (𝓝 a ×ˢ 𝓝[>] 0) (𝓝 (radialMomentCurve s a)) := by
  have hcont : Continuous (fun p : ℝ × ℝ => angularOffset s p.1 p.2 b) := by
    have := hL.continuous
    unfold angularOffset radialMomentCurve circleMap
    fun_prop
  have h := hcont.tendsto (a,0)
  rw [show angularOffset s a 0 b = radialMomentCurve s a by
    rw [angularOffset,mul_zero,add_zero,← radialMomentCurve_eq_circleMap]] at h
  rw [nhds_prod_eq] at h
  exact h.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

private theorem angular_exterior_deriv_eq {A V : ℂ → ℂ} {θ R u : ℝ}
    (hA : AnalyticAt ℂ A (circleMap 0 R θ)) (hV : AnalyticAt ℂ V (circleMap 0 R θ))
    (hR : u < R) (heq : ∀ r > u, A (circleMap 0 r θ) = V (circleMap 0 r θ)) :
    deriv A (circleMap 0 R θ) = deriv V (circleMap 0 R θ) := by
  let e := Complex.exp (θ*Complex.I)
  have hd : HasDerivAt (fun t : ℝ => circleMap 0 t θ) e R := by
    simpa only [circleMap_zero,Complex.ofReal_one,one_mul] using
      (hasDerivAt_id' R).ofReal_comp.mul_const e
  have ha := hA.differentiableAt.hasDerivAt.comp_of_eq R hd rfl
  have hv := hV.differentiableAt.hasDerivAt.comp_of_eq R hd rfl
  apply mul_right_cancel₀ (show e ≠ 0 from Complex.exp_ne_zero _)
  apply ha.unique
  apply hv.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hR] with t ht
  exact heq t ht

/-- The actual interior derivative of the Cauchy integral minus its
exterior continuation has the full boundary limit f'(a) / v'(a). -/
theorem angularCauchy_deriv_interior_limit (hL : LipschitzWith L s)
    (hp : Function.Periodic s (2*π)) (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U)
    (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hf : LipschitzWith N f) (hq : Function.Periodic f (2*π))
    (hdf : ∀ᵐ t, DifferentiableAt ℝ f t)
    (hfv : ContinuousAt (deriv f) a) (hvv : ContinuousAt (deriv (radialMomentCurve s)) a)
    (hne : deriv (radialMomentCurve s) a ≠ 0)
    {V : ℂ → ℂ} {δ : ℝ} (hV : ∀ w, δ < ‖w‖ → AnalyticAt ℂ V w)
    (heq : ∀ θ R : ℝ, δ < R → ‖radialMomentCurve s θ‖ < R →
      angularCauchy (radialMomentCurve s) f (circleMap 0 R θ) = V (circleMap 0 R θ))
    (ha : δ < ‖radialMomentCurve s a‖) :
    Tendsto (deriv (angularCauchy (radialMomentCurve s) f - V))
      (𝓝[angularInterior s] (radialMomentCurve s a))
      (𝓝 (deriv f a / deriv (radialMomentCurve s) a)) := by
  let v := radialMomentCurve s
  let A := angularCauchy v f
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  have hA := angularCauchy_analyticOnNhd hM (radialMomentCurve_periodic hp) hf.continuous
  have hsym := angularCauchy_deriv_symmetric_limit hL hp hl hb hd hf hq hdf hfv hvv hne
  have hc := (hV _ ha).deriv.continuousAt.tendsto
  have h₁ := angularOffset_tendsto hL a (-1)
  have h₂ := angularOffset_tendsto hL a 1
  have ht := hsym.add ((hc.comp h₂).sub (hc.comp h₁))
  rw [sub_self,add_zero] at ht
  apply angularInterior_tendsto_of_offset hL hp hl hb hd
  apply ht.congr'
  have hθ : Tendsto Prod.fst (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) (𝓝 a) := tendsto_fst
  have hd' : Tendsto Prod.snd (𝓝 a ×ˢ 𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpos := radialMomentCurve_norm_pos (fun t => hl.trans_le (hb t).1) a
  have hv := (hM.continuous.norm.tendsto a).comp hθ
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,hd'.eventually_lt hv hpos,
    hv.eventually (lt_mem_nhds ha), h₁.norm.eventually (lt_mem_nhds ha)] with p hd0 hd1 hγ hγ'
  obtain ⟨θ,d⟩ := p
  change 0 < d at hd0
  change d < ‖v θ‖ at hd1
  change δ < ‖v θ‖ at hγ
  have hmi : 0 < ‖v θ‖ + -1*d := by linarith
  have hpl : ‖v θ‖ < ‖v θ‖ + 1*d := by linarith
  have hpl0 := (norm_nonneg _).trans_lt hpl
  have hne₁ : angularOffset s θ d (-1) ∉ range v :=
    fun h => (show ‖v θ‖ + -1*d < ‖v θ‖ by linarith).ne ((radialMomentCurve_ray hp θ hmi).mp h)
  have hne₂ : angularOffset s θ d 1 ∉ range v :=
    fun h => hpl.ne' ((radialMomentCurve_ray hp θ hpl0).mp h)
  have he : deriv A (angularOffset s θ d 1) = deriv V (angularOffset s θ d 1) := by
    apply angular_exterior_deriv_eq (hA _ hne₂) _ hpl (fun R hR => heq θ R (hγ.trans hR) hR)
    apply hV
    rw [norm_circleMap_zero,abs_of_pos hpl0]
    exact hγ.trans hpl
  change deriv A (angularOffset s θ d (-1)) - deriv A (angularOffset s θ d 1) +
    (deriv V (angularOffset s θ d 1) - deriv V (angularOffset s θ d (-1))) =
      deriv (A - V) (angularOffset s θ d (-1))
  rw [he,deriv_sub (hA _ hne₁).differentiableAt (hV _ hγ').differentiableAt]
  ring

#print axioms angularInterior_tendsto_of_offset
#print axioms angularCauchy_deriv_interior_limit
end Wigner.Oval
end
