module
public import OvalAngularWinding

@[expose] public section

/-! A continuous extension of the interior Cauchy integral to the radial
contour and the jump identity on the continuation arcs. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {l U : ℝ} {L : ℝ≥0}

private theorem angular_radius_lower (hl : 1/2 < l) (hb : ∀ t, s t ∈ Icc l U) :
    ∃ d : ℝ, 0 < d ∧ ∀ t u, d * |s t - s u| ≤ ‖radialMomentCurve s t - radialMomentCurve s u‖ := by
  let g := fun x : ℝ => √x * exp (1-x)
  let h := fun x : ℝ => (2*x-1) * exp (1-x)/(2*√x)
  have hx (x) (hxx : x ∈ Icc l U) : 1/2 < x := hl.trans_le hxx.1
  have h0 (x) (hxx : x ∈ Icc l U) : 0 < x := lt_trans (by norm_num) (hx x hxx)
  have hc : ContinuousOn h (Icc l U) := by
    unfold h
    exact (by fun_prop : ContinuousOn (fun x => (2*x-1) * exp (1-x)) (Icc l U)).div
      (by fun_prop) (fun x hx' => by have := h0 x hx'; positivity)
  obtain ⟨x,hx',hm⟩ := isCompact_Icc.exists_isMinOn ⟨s 0,hb 0⟩ hc
  have hpos : 0 < h x := by
    have := hx x hx'
    have : 0 < 2*x-1 := by linarith
    have := h0 x hx'
    unfold h
    positivity
  have hd (y) (hy : y ∈ Icc l U) : HasDerivAt g (-h y) y := by
    have hy0 := h0 y hy
    have hi := ((hasDerivAt_id' y).sqrt hy0.ne').fun_mul ((hasDerivAt_id' y).const_sub 1).exp
    convert hi using 1
    unfold h
    field_simp
    nlinarith [Real.sq_sqrt hy0.le]
  have hg : Continuous g := by unfold g; fun_prop
  have hM (a b : ℝ) (ha : a ∈ Icc l U) (hb' : b ∈ Icc l U) (hab : a ≤ b) :
      g b - g a ≤ -h x * (b-a) := by
    apply (convex_Icc l U).image_sub_le_mul_sub_of_deriv_le hg.continuousOn _ _ a ha b hb' hab
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y (interior_subset hy)).deriv]
      exact neg_le_neg (hm (interior_subset hy))
  have hn (t) : ‖radialMomentCurve s t‖ = g (s t) := by
    rw [radialMomentCurve, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_of_nonneg (by positivity), one_mul]
  refine ⟨h x,hpos, fun t u => ?_⟩
  refine le_trans ?_ (abs_norm_sub_norm_le _ _)
  rw [hn, hn]
  rcases le_total (s t) (s u) with htu | hut
  · rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    linarith [hM _ _ (hb t) (hb u) htu, le_abs_self (g (s t)-g (s u))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    linarith [hM _ _ (hb u) (hb t) hut, neg_le_abs (g (s t)-g (s u))]

/-- The density is Lipschitz in the contour point. This uses monotonicity
of the radial modulus for s > 1/2 and needs no choice of angular lift. -/
theorem angularDensity_curve_bound (hl : 1/2 < l) (hb : ∀ t, s t ∈ Icc l U) (ρ : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t u, ‖angularDensity ρ s t - angularDensity ρ s u‖ ≤
      D * ‖radialMomentCurve s t - radialMomentCurve s u‖ := by
  obtain ⟨d,hd,h⟩ := angular_radius_lower hl hb
  let w := fun x => exp (-ρ*x)
  have hw : Continuous w := by unfold w; fun_prop
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc l U))
  have hB0 := (norm_nonneg _).trans (hB _ (hb 0))
  refine ⟨B/d,by positivity,fun t u => ?_⟩
  unfold angularDensity
  rw [← Complex.ofReal_sub, Complex.norm_real]
  change ‖(∫ v in 1..s t, w v) - (∫ v in 1..s u, w v)‖ ≤ _
  rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := B) (fun v hv => hB v (uIcc_subset_Icc (hb u) (hb t) (uIoc_subset_uIcc hv)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h t u) (div_nonneg hB0 hd.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem radialMomentCurve_ae_ne (hs : ∀ t, 0 < s t) (θ : ℝ) :
    ∀ᵐ t, radialMomentCurve s t ≠ radialMomentCurve s θ := by
  apply ae_iff.mpr
  have hu := countable_range (fun n : ℤ => θ + n • (2*π))
  refine (hu.mono ?_).measure_zero _
  intro t ht
  have he : radialMomentCurve s t = radialMomentCurve s θ := not_not.mp ht
  have he' := congrArg norm he
  rw [radialMomentCurve_eq_circleMap s t, radialMomentCurve_eq_circleMap s θ,
    he', circleMap_zero, circleMap_zero] at he
  have hne : (↑‖radialMomentCurve s θ‖ : ℂ) ≠ 0 :=
    by exact_mod_cast (radialMomentCurve_norm_pos hs θ).ne'
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hne he)
  refine ⟨n, ?_⟩
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [hn, Complex.ofReal_add, Complex.ofReal_zsmul, zsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring


private theorem angular_nearest {v f : ℝ → ℂ} {D : ℝ}
    (hv : IsCompact (range v)) (hD : 0 ≤ D)
    (hf : ∀ t u, ‖f t - f u‖ ≤ D * ‖v t - v u‖) :
    ∃ F : ℂ → ℂ, (∀ w t, ‖f t - F w‖ ≤ (2*D) * ‖v t - w‖) ∧
      (∀ θ, F (v θ) = f θ) ∧ (∀ θ, ContinuousAt F (v θ)) := by
  have hN (w : ℂ) : ∃ u, ∀ t, ‖v u - w‖ ≤ ‖v t - w‖ := by
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := hv.exists_isMinOn (range_nonempty v)
      (show Continuous (fun z => ‖z-w‖) by fun_prop).continuousOn
    exact ⟨u,fun t => hu (mem_range_self t)⟩
  choose N hN using hN
  let F := fun w => f (N w)
  have hb (w : ℂ) (t : ℝ) : ‖f t - F w‖ ≤ (2*D)*‖v t-w‖ := by
    refine (hf t (N w)).trans ?_
    have hi := norm_sub_le (v t - w) (v (N w) - w)
    rw [sub_sub_sub_cancel_right] at hi
    linarith [mul_le_mul_of_nonneg_left hi hD, mul_le_mul_of_nonneg_left (hN w t) hD]
  have he (θ : ℝ) : F (v θ) = f θ := by
    have h := hb (v θ) θ
    simpa [sub_eq_zero,eq_comm] using h
  refine ⟨F,hb,he,fun θ => ?_⟩
  rw [ContinuousAt, he, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_)
    (g := fun w => (2*D)*‖v θ - w‖)
  · simpa only [sub_self, norm_zero, mul_zero] using
      ((show Continuous (fun w => (2*D)*‖v θ - w‖) by fun_prop).continuousAt (x := v θ)).tendsto
  · rw [norm_sub_rev]
    exact hb w θ

/-- The singularity after subtracting the value at a nearest point is
bounded by twice the contour Lipschitz constant times the speed. -/
private theorem angular_cauchy_split {v f : ℝ → ℂ} {M : ℝ≥0} {D : ℝ}
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π))
    (hf : Continuous f) (hD : 0 ≤ D)
    (hb : ∀ t u, ‖f t - f u‖ ≤ D * ‖v t - v u‖) (hne : ∀ θ, ∀ᵐ t, v t ≠ v θ) :
    ∃ A F : ℂ → ℂ, (∀ θ, ContinuousAt A (v θ)) ∧ (∀ θ, ContinuousAt F (v θ)) ∧
      (∀ θ, F (v θ) = f θ) ∧ (∀ w ∉ range v,
        A w = angularCauchy v f w - F w * angularCauchy v (fun _ => 1) w) := by
  obtain ⟨F,hF,hFe,hFc⟩ := angular_nearest
    (hp.compact_of_continuous (by positivity) hv.continuous) hD hb
  let G := fun (w : ℂ) (t : ℝ) => (f t - F w) * deriv v t / (v t-w)
  let A := fun w => (2*π*Complex.I)⁻¹ * ∫ t in -π..π, G w t
  have hm (w : ℂ) : Measurable (G w) :=
    ((hf.measurable.sub_const _).mul (measurable_deriv _)).div (hv.continuous.measurable.sub_const _)
  have hg (w : ℂ) (t) : ‖G w t‖ ≤ 2*D*M := by
    unfold G
    rw [norm_div,norm_mul]
    by_cases h : v t-w = 0
    · rw [h,norm_zero,div_zero]
      positivity
    rw [div_le_iff₀ (norm_pos_iff.mpr h)]
    exact (mul_le_mul (hF w t) (norm_deriv_le_of_lipschitz hv)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨A,F,?_,hFc,hFe,?_⟩
  · intro θ
    have h : Tendsto (fun w => ∫ t in -π..π, G w t) (𝓝 (v θ))
        (𝓝 (∫ t in -π..π, G (v θ) t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2*D*M)
        (Eventually.of_forall (fun w => (hm w).aestronglyMeasurable))
        (Eventually.of_forall (fun w => Eventually.of_forall (fun t _ => hg w t)))
        intervalIntegrable_const ?_
      filter_upwards [hne θ] with t ht _
      exact (((tendsto_const_nhds.sub (hFc θ).tendsto).mul_const (deriv v t)).div
        (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr ht))
    exact h.const_mul _
  · intro w hw
    have hw' : ∀ t, v t - w ≠ 0 :=
      fun t => sub_ne_zero.mpr (fun h => hw ⟨t,h⟩)
    have hi : IntervalIntegrable (deriv v) volume (-π) π :=
      (intervalIntegrable_const (c := (M:ℝ))).mono_fun' (measurable_deriv v).aestronglyMeasurable
        (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hv))
    have hj (g : ℝ → ℂ) (h : Continuous g) :
        IntervalIntegrable (fun t => g t * deriv v t / (v t-w)) volume (-π) π := by
      have hu : Continuous (fun t => (v t - w)⁻¹) :=
        (hv.continuous.sub continuous_const).inv₀ hw'
      simpa only [div_eq_mul_inv] using (hi.continuousOn_mul h.continuousOn).mul_continuousOn
        hu.continuousOn
    have he (t) : G w t = f t * deriv v t / (v t-w) - F w * deriv v t / (v t-w) := by
      unfold G
      ring
    have hu (t) : F w * deriv v t / (v t-w) = F w * (1 * deriv v t / (v t-w)) := by ring
    unfold A angularCauchy
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hj _ hf) (hj (fun _ => F w) continuous_const)]
    simp_rw [hu,intervalIntegral.integral_const_mul]
    ring


/-- The open region on the interior side of the radial contour, including the pole. -/
def angularInterior (s : ℝ → ℝ) : Set ℂ :=
  {w | ∃ θ R : ℝ, 0 ≤ R ∧ R < ‖radialMomentCurve s θ‖ ∧ circleMap 0 R θ = w}

theorem angularInterior_avoids (hp : Function.Periodic s (2*π)) (hs : ∀ t, 0 < s t) :
    angularInterior s ⊆ (range (radialMomentCurve s))ᶜ := by
  rintro _ ⟨θ,R,hR,hR',rfl⟩
  rcases hR.eq_or_lt with h | h
  · rintro ⟨t,ht⟩
    have h0 := radialMomentCurve_norm_pos hs t
    rw [ht,norm_circleMap_zero,← h,abs_zero] at h0
    exact lt_irrefl _ h0
  · exact fun hz => hR'.ne ((radialMomentCurve_ray hp θ h).mp hz)

theorem angularInterior_open (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t) :
    IsOpen (angularInterior s) := by
  let v := radialMomentCurve s
  let W := angularCauchy v (fun _ => 1)
  have hpv := radialMomentCurve_periodic hp
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  have ho : IsOpen (range v)ᶜ :=
    (hpv.compact_of_continuous (by positivity) hM.continuous).isClosed.isOpen_compl
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hw' := angularInterior_avoids hp (fun t => hl.trans_le (hb t).1) hw
  have hw1 : W w = 1 := by
    obtain ⟨θ,R,hR,hR',rfl⟩ := hw
    exact angularCauchy_one_inner hL hp hl hb hd θ hR hR'
  have hc : ContinuousAt W w :=
    (angularCauchy_analyticOnNhd hM hpv continuous_const _ hw').continuousAt
  filter_upwards [ho.mem_nhds hw', hc.eventually_ne (hw1.symm ▸ one_ne_zero)] with z hz hz'
  have he : circleMap 0 ‖z‖ z.arg = z := by rw [circleMap_zero,Complex.norm_mul_exp_arg_mul_I]
  refine ⟨z.arg, ‖z‖, norm_nonneg _, ?_, he⟩
  by_contra! hn
  rcases hn.eq_or_lt with heq | hlt
  · apply hz
    exact ⟨z.arg, (radialMomentCurve_eq_circleMap s z.arg).trans (heq ▸ he)⟩
  · apply hz'
    exact he ▸ angularCauchy_one_outer hL hp hl hb hd z.arg hlt

/-- A continuous representative of the inside branch up to the contour.
On each eligible boundary point its value is the outside continuation plus fρ. -/
theorem angularCauchy_inner_extension (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 1/2 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (ρ : ℝ) (δ : ℝ) {V : ℂ → ℂ}
    (hc : ∀ w, δ < ‖w‖ → ContinuousAt V w)
    (he : ∀ θ R : ℝ, δ < R → ‖radialMomentCurve s θ‖ < R →
      angularCauchy (radialMomentCurve s) (angularDensity ρ s) (circleMap 0 R θ) =
        V (circleMap 0 R θ)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (angularInterior s) ∧
      EqOn H (angularCauchy (radialMomentCurve s) (angularDensity ρ s)) (angularInterior s) ∧
      (∀ θ, ContinuousAt H (radialMomentCurve s θ)) ∧
      (∀ θ, δ < ‖radialMomentCurve s θ‖ →
        H (radialMomentCurve s θ) - V (radialMomentCurve s θ) = angularDensity ρ s θ) := by
  let v := radialMomentCurve s
  let f := angularDensity ρ s
  have hl0 := lt_trans (by norm_num : (0:ℝ) < 1/2) hl
  have hs (t) := hl0.trans_le (hb t).1
  have hpv := radialMomentCurve_periodic hp
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl0 hb hd).1
  obtain ⟨N,hN⟩ := (angularDensity_regular hL hb hd ρ).1
  obtain ⟨D,hD,hbD⟩ := angularDensity_curve_bound hl hb ρ
  obtain ⟨A,F,hA,hF,hFe,hAF⟩ := angular_cauchy_split hM hpv hN.continuous hD hbD
    (radialMomentCurve_ae_ne hs)
  have hI : EqOn (A+F) (angularCauchy v f) (angularInterior s) := by
    intro w hw
    have hw' := angularInterior_avoids hp hs hw
    obtain ⟨θ,R,hR,hR',rfl⟩ := hw
    rw [Pi.add_apply,hAF _ hw',angularCauchy_one_inner hL hp hl0 hb hd θ hR hR',
      mul_one,sub_add_cancel]
  refine ⟨A+F,?_,hI,fun θ => (hA θ).add (hF θ),?_⟩
  · intro w hw
    have ha := angularCauchy_analyticOnNhd hM hpv hN.continuous _ (angularInterior_avoids hp hs hw)
    apply ha.congr
    filter_upwards [(angularInterior_open hL hp hl0 hb hd).mem_nhds hw] with z hz
    exact (hI hz).symm
  · intro θ hθ
    let ray := fun R : ℝ => circleMap 0 R θ
    have hr : Tendsto ray (𝓝[>] ‖v θ‖) (𝓝 (v θ)) := by
      have hr' := (show Continuous ray by unfold ray circleMap; fun_prop).continuousAt (x := ‖v θ‖)
      have h0 : ray ‖v θ‖ = v θ := (radialMomentCurve_eq_circleMap s θ).symm
      rw [ContinuousAt,h0] at hr'
      exact hr'.mono_left nhdsWithin_le_nhds
    have heq : A ∘ ray =ᶠ[𝓝[>] ‖v θ‖] V ∘ ray := by
      filter_upwards [self_mem_nhdsWithin] with R hR
      have hR' : ‖v θ‖ < R := hR
      have hne : ray R ∉ range v := fun h =>
        hR'.ne' ((radialMomentCurve_ray hp θ ((norm_nonneg _).trans_lt hR')).mp h)
      rw [Function.comp_apply,Function.comp_apply,hAF _ hne,
        angularCauchy_one_outer hL hp hl0 hb hd θ hR', mul_zero, sub_zero]
      exact he θ R (hθ.trans hR') hR'
    have hv := tendsto_nhds_unique_of_eventuallyEq ((hA θ).tendsto.comp hr)
      ((hc _ hθ).tendsto.comp hr) heq
    rw [Pi.add_apply,hv,hFe,add_sub_cancel_left]

#print axioms angularCauchy_inner_extension

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ C : ℝ}

/-- The common moment jump. On the entire interior above the continuation
threshold the difference is holomorphic. It has a continuous representative
up to all the eligible boundary points with values fρ(s(θ)). -/
theorem HasRadialMask.angular_jump (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 1/2 < l)
    (hs : ∀ t, l ≤ κ * r t^2) (hC : 0 ≤ C)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t) :
    let s := fun t => κ*r t^2
    let δ := exp (-(critical-(1-l)/2))
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (angularInterior s ∩ {w | δ < ‖w‖}) ∧
      EqOn J (angularCauchy (radialMomentCurve s) (angularDensity ρ s) - angularLaurent ρ s)
        (angularInterior s) ∧
      ∀ θ, δ < ‖radialMomentCurve s θ‖ →
        ContinuousAt J (radialMomentCurve s θ) ∧
        J (radialMomentCurve s θ) = angularDensity ρ s θ := by
  let s := fun t => κ*r t^2
  let δ := exp (-(critical-(1-l)/2))
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l U := ⟨hs t, hU (mem_range_self t)⟩
  have hl0 := lt_trans (by norm_num : (0:ℝ) < 1/2) hl
  have ha (w : ℂ) (hw : δ < ‖w‖) : AnalyticAt ℂ (angularLaurent ρ s) w :=
    (hr.angular_laurent hK hc hκ hρ hl0.le hs hC hE hL hd hw).1
  obtain ⟨H,hH,hEq,hcH,hJump⟩ := angularCauchy_inner_extension hL hp hl hb hd ρ δ
    (fun w hw => (ha w hw).continuousAt)
    (fun θ _ hR hR' => hr.angular_cauchy_continuation hK hc hκ hρ hl0 hs hC hE hL hd θ hR hR')
  exact ⟨H - angularLaurent ρ s,
    fun w hw => (hH w hw.1).sub (ha w hw.2),
    fun _ hw => congrArg (· - _) (hEq hw),
    fun θ hθ => ⟨(hcH θ).sub (ha _ hθ).continuousAt, hJump θ hθ⟩⟩

#print axioms HasRadialMask.angular_jump
end Wigner.Oval
end
