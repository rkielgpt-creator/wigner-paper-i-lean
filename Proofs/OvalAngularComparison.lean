module
public import OvalAngularDerivative

@[expose] public section

/-! The logarithmic jump of the derivative at two exterior radii. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {f g : ℝ → ℂ} {l U C θ : ℝ} {L N : ℝ≥0}

private theorem angularCauchy_deriv_period {v : ℝ → ℂ} {M : ℝ≥0} {w : ℂ}
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π))
    (hdv : ∀ᵐ t, DifferentiableAt ℝ v t) (hf : LipschitzWith N f)
    (hq : Function.Periodic f (2*π)) (hg : Measurable g)
    (hdf : ∀ᵐ t, HasDerivAt f (g t) t) (hw : w ∉ range v) (θ : ℝ) :
    deriv (angularCauchy v f) w =
      (2*π*Complex.I)⁻¹ * ∫ t in θ-π..θ+π, g t / (v t - w) := by
  have hp' : Function.Periodic (fun t => deriv f t / (v t - w)) (2*π) := by
    intro t
    dsimp only
    rw [← deriv_comp_add_const, hq.funext, hp t]
  have he (a b : ℝ) :
      (∫ t in a..b, g t / (v t - w)) = (∫ t in a..b, deriv f t / (v t - w)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hdf] with t ht _
    rw [ht.deriv]
  have h := hp'.intervalIntegral_add_eq (θ-π) (-π)
  rw [show θ-π+2*π = θ+π by ring, show -π+2*π = π by ring] at h
  rw [angularCauchy_deriv hv hp hdv hf hq hg hdf hw, he, he (θ-π), h]

private theorem angularCauchy_deriv_pair (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hf : LipschitzWith N f) (hq : Function.Periodic f (2*π))
    (hg : Measurable g) (hC : ∀ t, ‖g t‖ ≤ C)
    (hdf : ∀ᵐ t, HasDerivAt f (g t) t) (θ : ℝ) {d : ℝ} (hd0 : 0 < d) :
    deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 1) -
    deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 2) =
    (2*π*Complex.I)⁻¹ *
      ((∫ y in 0..π, g (θ-y) * angularOffsetPair s θ d (θ-y)) +
       (∫ y in 0..π, g (θ+y) * angularOffsetPair s θ d (θ+y))) := by
  let v := radialMomentCurve s
  let H := fun t => g t * angularOffsetPair s θ d t
  let F := fun a t => g t / (v t - angularOffset s θ d a)
  obtain ⟨⟨M,hM⟩,hdM⟩ := radialMomentCurve_regular hL hl hb hd
  have hP := radialMomentCurve_periodic hp
  have hne {a : ℝ} (ha : 0 < a) : angularOffset s θ d a ∉ range v := by
    rw [angularOffset, radialMomentCurve_ray hp θ (by positivity)]
    exact (lt_add_of_pos_right _ (mul_pos ha hd0)).ne'
  have hi {a : ℝ} (ha : 0 < a) (b c : ℝ) : IntervalIntegrable (F a) volume b c := by
    have hi' : IntervalIntegrable g volume b c :=
      (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable (Eventually.of_forall hC)
    have hc : Continuous (fun t => (v t - angularOffset s θ d a)⁻¹) :=
      (hM.continuous.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (fun h => hne ha ⟨t,h⟩))
    simpa only [F,div_eq_mul_inv] using hi'.mul_continuousOn hc.continuousOn
  have he : H = fun t => F 1 t - F 2 t := by
    ext t
    simp only [H,angularOffsetPair,F,v,div_eq_mul_inv,mul_sub]
  have hiH (b c : ℝ) : IntervalIntegrable H volume b c := by
    rw [he]
    exact (hi zero_lt_one b c).sub (hi zero_lt_two b c)
  have hder {a : ℝ} (ha : 0 < a) := angularCauchy_deriv_period hM hP hdM hf hq hg hdf (hne ha) θ
  change _ = _ * ((∫ y in 0..π, H (θ-y)) + (∫ y in 0..π, H (θ+y)))
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_zero,add_zero,intervalIntegral.integral_add_adjacent_intervals (hiH _ _) (hiH _ _),
    he,intervalIntegral.integral_sub (hi zero_lt_one _ _) (hi zero_lt_two _ _),
    hder zero_lt_one,hder zero_lt_two, mul_sub]

variable {z₁ z₂ u₁ u₂ : ℂ}

/-- The secants are divided by signed increments on the two sides.
The measurable derivative representative need only agree almost everywhere. -/
theorem angularCauchy_deriv_pair_limit (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hf : LipschitzWith N f) (hq : Function.Periodic f (2*π))
    (hg : Measurable g) (hC : ∀ t, ‖g t‖ ≤ C)
    (hdf : ∀ᵐ t, HasDerivAt f (g t) t)
    (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0)
    (hv₁ : Tendsto (fun h : ℝ => (radialMomentCurve s (θ+h) - radialMomentCurve s θ) / (h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z₁)))
    (hv₂ : Tendsto (fun h : ℝ => (radialMomentCurve s (θ-h) - radialMomentCurve s θ) / -(h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z₂)))
    (hu₁ : Tendsto (fun h : ℝ => g (θ+h)) (𝓝[>] 0) (𝓝 u₁))
    (hu₂ : Tendsto (fun h : ℝ => g (θ-h)) (𝓝[>] 0) (𝓝 u₂)) :
    Tendsto (fun d => deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 1) -
      deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 2))
      (𝓝[>] 0) (𝓝 ((2*π*Complex.I)⁻¹ * (↑(log 2) / Complex.exp (θ*Complex.I)) *
        (u₁ / z₁ - u₂ / z₂))) := by
  have hr := angular_offset_half_limit (θ := θ) (σ := 1) hL hp hl hb hd hg hC
    (by norm_num) hz₁ (by simpa only [one_mul] using hv₁) (u := u₁) (by simpa only [one_mul] using hu₁)
  have hl' := angular_offset_half_limit (θ := θ) (σ := -1) (z := -z₂) hL hp hl hb hd hg hC
    (by norm_num) (by simpa using hz₂)
    (by simpa only [neg_one_mul,← sub_eq_add_neg,mul_neg,div_neg,neg_neg] using hv₂.neg)
    (u := u₂) (by simpa only [neg_one_mul,← sub_eq_add_neg] using hu₂)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg,div_neg] at hr hl'
  have h := (hl'.add hr).const_mul (2*π*Complex.I)⁻¹
  convert h.congr' (f₂ := fun d => deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 1) -
    deriv (angularCauchy (radialMomentCurve s) f) (angularOffset s θ d 2))
    (by
      filter_upwards [self_mem_nhdsWithin] with d hd0
      exact (angularCauchy_deriv_pair hL hp hl hb hd hf hq hg hC hdf θ hd0).symm) using 2
  ring

#print axioms angularCauchy_deriv_pair_limit

set_option maxHeartbeats 600000 in
private theorem angular_deriv_equal_ray {A V : ℂ → ℂ} {R u : ℝ}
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

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ D : ℝ}

/-- At every point above the threshold, exterior continuation forces
the two one-sided ratios to agree. Here g represents the derivative
of the boundary density and z₁,z₂ are the two rotated tangent vectors. -/
theorem HasRadialMask.angular_slope_ratio (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 < l)
    (hs : ∀ t, l ≤ κ * r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t)
    (hγ : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) θ‖)
    (hg : Measurable g) (hC : ∀ t, ‖g t‖ ≤ C)
    (hdf : ∀ᵐ t, HasDerivAt (angularDensity ρ (fun t => κ*r t^2)) (g t) t)
    (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0)
    (hv₁ : Tendsto (fun h : ℝ => (radialMomentCurve (fun t => κ*r t^2) (θ+h) -
        radialMomentCurve (fun t => κ*r t^2) θ) / (h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z₁)))
    (hv₂ : Tendsto (fun h : ℝ => (radialMomentCurve (fun t => κ*r t^2) (θ-h) -
        radialMomentCurve (fun t => κ*r t^2) θ) / -(h:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (θ*Complex.I) * z₂)))
    (hu₁ : Tendsto (fun h : ℝ => g (θ+h)) (𝓝[>] 0) (𝓝 u₁))
    (hu₂ : Tendsto (fun h : ℝ => g (θ-h)) (𝓝[>] 0) (𝓝 u₂)) :
    u₁ / z₁ = u₂ / z₂ := by
  let s := fun t => κ*r t^2
  let v := radialMomentCurve s
  let f := angularDensity ρ s
  let A := angularCauchy v f
  let V := angularLaurent ρ s
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l U := ⟨hs t, hU (mem_range_self t)⟩
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  obtain ⟨N,hN⟩ := (angularDensity_regular hL hb hd ρ).1
  have hP := radialMomentCurve_periodic hp
  have hQ : Function.Periodic f (2*π) :=
    hp.comp (fun y => (↑(∫ u in 1..y, exp (-ρ*u)) : ℂ))
  have hA := angularCauchy_analyticOnNhd hM hP hN.continuous
  have hV (w : ℂ) (hw : exp (-(critical-(1-l)/2)) < ‖w‖) : AnalyticAt ℂ V w :=
    (hr.angular_laurent hK hc hκ hρ hl.le hs hD hE hL hd hw).1
  have heq (R : ℝ) (hR : ‖v θ‖ < R) : A (circleMap 0 R θ) = V (circleMap 0 R θ) :=
    hr.angular_cauchy_continuation hK hc hκ hρ hl hs hD hE hL hd θ (hγ.trans hR) hR
  have hder {R : ℝ} (hR : ‖v θ‖ < R) :
      deriv A (circleMap 0 R θ) = deriv V (circleMap 0 R θ) := by
    have hR0 := (norm_nonneg _).trans_lt hR
    apply angular_deriv_equal_ray _ _ hR heq
    · exact hA _ (fun hz => hR.ne' ((radialMomentCurve_ray hp θ hR0).mp hz))
    · apply hV
      rw [norm_circleMap_zero,abs_of_pos hR0]
      exact hγ.trans hR
  have ht {a : ℝ} (ha : 0 < a) :
      Tendsto (fun d => deriv A (angularOffset s θ d a)) (𝓝[>] 0) (𝓝 (deriv V (v θ))) := by
    have ho : Tendsto (fun d => angularOffset s θ d a) (𝓝[>] 0) (𝓝 (v θ)) := by
      have h : Continuous (fun d => angularOffset s θ d a) := by unfold angularOffset circleMap; fun_prop
      apply (show Tendsto _ (𝓝 (0:ℝ)) (𝓝 (v θ)) from ?_).mono_left nhdsWithin_le_nhds
      simpa only [angularOffset,mul_zero,add_zero,← radialMomentCurve_eq_circleMap] using
        (h.tendsto 0)
    apply (((hV _ hγ).deriv.continuousAt.tendsto).comp ho).congr'
    filter_upwards [self_mem_nhdsWithin] with d hd0
    exact (hder (lt_add_of_pos_right _ (mul_pos ha hd0))).symm
  have h0 := (ht zero_lt_one).sub (ht zero_lt_two)
  rw [sub_self] at h0
  have hlim := angularCauchy_deriv_pair_limit hL hp hl hb hd hN hQ hg hC hdf
    hz₁ hz₂ hv₁ hv₂ hu₁ hu₂
  have he := tendsto_nhds_unique hlim h0
  have hl2 : (↑(log 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_pos (by norm_num)).ne'
  have hc0 : (2*π*Complex.I : ℂ)⁻¹ * (↑(log 2) / Complex.exp (θ*Complex.I)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero))
      (div_ne_zero hl2 (Complex.exp_ne_zero _))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc0)

#print axioms HasRadialMask.angular_slope_ratio
end Wigner.Oval
end
