module
public import OvalAngularMoment

@[expose] public section

/-! The exterior power series in the reciprocal variable. The coefficient
bound is only required on a tail. The series is identified with the actual
parametrized Cauchy integral near infinity, then along every exterior ray
above the threshold by the identity theorem. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock FormalMultilinearSeries
open scoped NNReal Pointwise

/-- The k = 0 coefficient is zero by division by zero. -/
def angularLaurent (ρ : ℝ) (s : ℝ → ℝ) (w : ℂ) :=
  ofScalarsSum (fun k => angularMoment k ρ s / (k : ℂ)) w⁻¹

private theorem angularLaurent_of_decay {m : ℕ → ℂ} {γ D : ℝ} (hD : 0 ≤ D)
    (hm : ∀ᶠ k : ℕ in atTop, ‖m k‖ ≤ D * √k * exp (-γ*k))
    {w : ℂ} (hw : exp (-γ) < ‖w‖) :
    AnalyticAt ℂ (fun z : ℂ => ofScalarsSum (fun k => m k / (k : ℂ)) z⁻¹) w ∧
    HasSum (fun k : ℕ => m k / ((k : ℂ) * w^k))
      (ofScalarsSum (fun k => m k / (k : ℂ)) w⁻¹) := by
  let p := ofScalars ℂ (fun k => m k / (k : ℂ))
  let R : ℝ≥0 := ⟨exp γ, (exp_pos _).le⟩
  have hR : (R : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_isBigO
    apply Asymptotics.IsBigO.of_bound D
    filter_upwards [hm, eventually_ge_atTop 1] with k hk hk1
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) < k := by linarith
    have hh : √k ≤ k := Real.sqrt_le_iff.mpr ⟨hk0.le, by nlinarith⟩
    have hRval : (R : ℝ) = exp γ := rfl
    simp only [p, hRval, ofScalars_norm, norm_div, Complex.norm_natCast,
      Real.norm_of_nonneg (show 0 ≤ ‖m k‖ / (k : ℝ) * exp γ ^ k by positivity), norm_one,
      mul_one]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hk0.le)
      (show 0 ≤ exp γ ^ k by positivity)).trans ?_
    rw [Real.exp_mul_natCast, Real.exp_neg, inv_pow, div_mul_eq_mul_div,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, div_le_iff₀ hk0]
    exact mul_le_mul_of_nonneg_left hh hD
  have hw0 := lt_trans (exp_pos _) hw
  have hw' : w⁻¹ ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_inv]
    refine lt_of_lt_of_le ?_ hR
    rw [ENNReal.coe_nnreal_eq, show (R : ℝ) = exp γ by rfl, ENNReal.ofReal_lt_ofReal_iff (exp_pos _)]
    simpa only [Real.exp_neg, inv_inv] using
      (inv_lt_inv₀ hw0 (exp_pos (-γ))).mpr hw
  have hr : 0 < p.radius := lt_of_le_of_lt bot_le (Metric.mem_eball.mp hw')
  refine ⟨((p.hasFPowerSeriesOnBall hr).analyticOnNhd _ hw').comp
    (f := fun z : ℂ => z⁻¹) (analyticAt_id.inv (norm_pos_iff.mp hw0)), ?_⟩
  apply (p.hasSum hw').congr_fun
  intro k
  simp only [p, ofScalars_apply_eq, smul_eq_mul, inv_pow, div_eq_mul_inv, mul_inv, mul_assoc]

variable {K : Set ℂ} {r s : ℝ → ℝ} {κ ρ l C : ℝ} {L : ℝ≥0}

/-- The exact open exterior region of the common moment estimate. -/
theorem HasRadialMask.angular_laurent (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 ≤ l)
    (hs : ∀ t, l ≤ κ * r t^2) (hC : 0 ≤ C)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t)
    {w : ℂ} (hw : exp (-(critical-(1-l)/2)) < ‖w‖) :
    AnalyticAt ℂ (angularLaurent ρ (fun t => κ*r t^2)) w ∧
    HasSum (fun k : ℕ => angularMoment k ρ (fun t => κ*r t^2) / ((k : ℂ) * w^k))
      (angularLaurent ρ (fun t => κ*r t^2) w) := by
  refine angularLaurent_of_decay (m := fun k => angularMoment k ρ (fun t => κ*r t^2))
    (D := √((exp (l/2)+C)*(1+C+√(κ*volume.real K/π))*exp 4)) (sqrt_nonneg _) ?_ hw
  filter_upwards [hE, eventually_ge_atTop 1] with k hk hk1
  exact hr.angular_moment_decay hK hc hκ hρ hl hs (Nat.one_le_iff_ne_zero.mp hk1) hC hk hL hd

#print axioms HasRadialMask.angular_laurent

private theorem angular_pairing_deriv {F G H : ℝ → ℂ} {L : ℝ≥0}
    (hf : Continuous F) (hg : LipschitzWith L G)
    (hd : ∀ᵐ t, HasDerivAt G (H t) t) :
    HasDerivAt (fun h : ℝ => ∫ t in -π..π, F t * G (t+h))
      (∫ t in -π..π, F t * H t) 0 := by
  let D := fun h t : ℝ => h⁻¹ • (F t * G (t+h) - F t * G t)
  have hc := hg.continuous
  have hi (h : ℝ) : Continuous (fun t => F t * G (t+h)) := by fun_prop
  have he (h : ℝ) :
      h⁻¹ • ((∫ t in -π..π, F t * G (t+(0+h))) - ∫ t in -π..π, F t * G (t+0)) =
        ∫ t in -π..π, D h t := by
    unfold D
    simp only [zero_add, add_zero, intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_sub ((hi h).intervalIntegrable _ _)
        ((show Continuous (fun t => F t * G t) by fun_prop).intervalIntegrable _ _)]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp_rw [he, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*L) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall (fun h =>
      (show Continuous (D h) by unfold D; fun_prop).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [D, ← mul_sub, norm_smul, norm_inv, norm_mul]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hh')]
    have hb := hg.norm_sub_le (t+h) t
    rw [add_sub_cancel_left] at hb
    exact (mul_le_mul (hB t (Ioc_subset_Icc_self ht)) hb (norm_nonneg _)
      ((norm_nonneg _).trans (hB t (Ioc_subset_Icc_self ht)))).trans_eq (by ring)
  · filter_upwards [ae_restrict_of_ae hd] with t ht
    exact (ht.const_mul (F t)).tendsto_slope_zero

private theorem angular_pairing_parts {F G F' G' : ℝ → ℂ} {L M : ℝ≥0}
    (hF : Function.Periodic F (2*π)) (hG : Function.Periodic G (2*π))
    (hf : LipschitzWith L F) (hg : LipschitzWith M G)
    (hdf : ∀ᵐ t, HasDerivAt F (F' t) t) (hdg : ∀ᵐ t, HasDerivAt G (G' t) t) :
    (∫ t in -π..π, F t * G' t) = -(∫ t in -π..π, G t * F' t) := by
  have he : (fun h : ℝ => ∫ t in -π..π, F t * G (t+h)) =
      (fun h : ℝ => ∫ t in -π..π, G t * F (t+h)) ∘ (fun h => -h) := by
    funext h
    let P := fun t => G t * F (t+ -h)
    have hp : Function.Periodic P (2*π) := by
      intro t
      simp only [P, hG t, add_right_comm t (2*π) (-h), hF _]
    have hi := hp.intervalIntegral_add_eq (-π+h) (-π)
    rw [show -π+h+2*π = π+h by ring, show -π+2*π = π by ring,
      ← intervalIntegral.integral_comp_add_right] at hi
    change _ = ∫ t in -π..π, P t
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [P, add_neg_cancel_right, mul_comm]
  have h := angular_pairing_deriv hf.continuous hg hdg
  rw [he] at h
  have hi := angular_pairing_deriv hg.continuous hf hdf
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  simpa using h.unique (hi.scomp_of_eq 0 hn (neg_zero.symm))

/-- The boundary density fρ(s(t)), fixed to vanish when s(t) = 1. -/
def angularDensity (ρ : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℂ :=
  ↑(∫ u in 1..s t, exp (-ρ*u))

variable {U : ℝ}

theorem angularDensity_regular (hL : LipschitzWith L s)
    (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t) (ρ : ℝ) :
    (∃ M, LipschitzWith M (angularDensity ρ s)) ∧
    (∀ᵐ t, HasDerivAt (angularDensity ρ s) ↑(exp (-ρ*s t) * deriv s t) t) := by
  let w := fun u => exp (-ρ*u)
  let P := fun v => ∫ u in 1..v, w u
  have hw : Continuous w := by unfold w; fun_prop
  have hP (v : ℝ) : HasDerivAt P (w v) v :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  refine ⟨?_, hd.mono (fun t ht => ((hP _).comp t ht.hasDerivAt).ofReal_comp)⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := l) (b := U)).exists_bound_of_continuousOn
    hw.continuousOn
  have hB0 := (norm_nonneg _).trans (hB _ (hb 0))
  refine ⟨⟨B*L, by positivity⟩, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
  intro x y
  unfold angularDensity
  rw [← Complex.ofReal_sub, Complex.norm_real]
  change ‖(∫ v in 1..s x, w v) - (∫ v in 1..s y, w v)‖ ≤ B*L*‖x-y‖
  rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := B) (fun u hu => hB u (uIcc_subset_Icc (hb y) (hb x) (uIoc_subset_uIcc hu)))).trans ?_
  rw [← Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.norm_sub_le x y) hB0

theorem radialMomentCurve_regular (hL : LipschitzWith L s)
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t) :
    (∃ M, LipschitzWith M (radialMomentCurve s)) ∧
    (∀ᵐ t, DifferentiableAt ℝ (radialMomentCurve s) t) := by
  let E := fun t : ℝ => Complex.exp (t*Complex.I)
  have hE (t : ℝ) : HasDerivAt E (E t * Complex.I) t := by
    simpa only [E, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  have he : LipschitzWith 1 E := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hE t).differentiableAt)
    intro t
    rw [← NNReal.coe_le_coe, (hE t).deriv]
    simp [E]
  constructor
  · let A := Metric.closedBall (0:ℂ) 1 ×ˢ Icc l U
    let F := fun q : ℂ × ℝ => q.1 * ↑(√q.2 * exp (1-q.2))
    have hf : ContDiffOn ℝ 1 F A := by
      have hn : ∀ q ∈ A, q.2 ≠ 0 := fun q hq => (hl.trans_le hq.2.1).ne'
      have hs : ContDiffOn ℝ 1 (fun q : ℂ × ℝ => √q.2 * exp (1-q.2)) A :=
        ((contDiff_snd.contDiffOn).sqrt hn).mul (by fun_prop)
      exact contDiff_fst.contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hs)
    obtain ⟨M,hM⟩ := hf.exists_lipschitzOnWith one_ne_zero
      ((convex_closedBall (0:ℂ) 1).prod (convex_Icc l U))
      ((isCompact_closedBall (0:ℂ) 1).prod isCompact_Icc)
    have hm : MapsTo (fun t => (E t, s t)) univ A := by
      intro t _
      exact ⟨by simp [E], hb t⟩
    have hresult := lipschitzOnWith_univ.mp (hM.comp (he.prodMk hL).lipschitzOnWith hm)
    change ∃ M, LipschitzWith M (F ∘ (fun t => (E t, s t)))
    exact ⟨_, hresult⟩
  · filter_upwards [hd] with t ht
    have hu := (ht.hasDerivAt.sqrt (hl.trans_le (hb t).1).ne').fun_mul
      (ht.hasDerivAt.const_sub 1).exp
    exact ((hE t).fun_mul hu.ofReal_comp).differentiableAt

theorem radialMomentCurve_periodic (hp : Function.Periodic s (2*π)) :
    Function.Periodic (radialMomentCurve s) (2*π) := by
  intro t
  simp only [radialMomentCurve,hp t,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

private theorem angular_power_lipschitz {v : ℝ → ℂ} {M : ℝ≥0}
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π)) (n : ℕ) :
    ∃ N, LipschitzWith N (fun t => v t ^ n) := by
  obtain ⟨R,hR⟩ := (hp.compact_of_continuous (by positivity) hv.continuous).isBounded.exists_norm_le
  have hm : MapsTo v univ (Metric.closedBall (0:ℂ) R) :=
    fun t _ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hR _ (mem_range_self t)
  obtain ⟨N,hN⟩ := (show ContDiffOn ℝ 1 (fun z : ℂ => z ^ n)
    (Metric.closedBall (0:ℂ) R) by fun_prop).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hi := lipschitzOnWith_univ.mp (hN.comp hv.lipschitzOnWith hm)
  exact ⟨_, hi⟩

/-- At index n + 1 the coefficient is the negative Cauchy moment of degree n. -/
theorem angularMoment_div_eq (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (ρ : ℝ) (n : ℕ) :
    angularMoment (n+1) ρ s / ((n+1 : ℕ) : ℂ) =
      (2*π*Complex.I)⁻¹ * (-(∫ t in -π..π, angularDensity ρ s t *
        radialMomentCurve s t ^ n * deriv (radialMomentCurve s) t)) := by
  obtain ⟨⟨M, hM⟩, hdM⟩ := radialMomentCurve_regular hL hl hb hd
  obtain ⟨⟨N, hN⟩, hdN⟩ := angularDensity_regular hL hb hd ρ
  have hP := radialMomentCurve_periodic hp
  obtain ⟨A, hA⟩ := angular_power_lipschitz hM hP (n+1)
  have hQ : Function.Periodic (angularDensity ρ s) (2*π) :=
    hp.comp (fun v => (↑(∫ u in 1..v, exp (-ρ*u)) : ℂ))
  have h := angular_pairing_parts (hP.comp (fun z => z^(n+1))) hQ hA hN
    (F' := fun t => ((n+1 : ℕ) : ℂ) * radialMomentCurve s t ^ n *
      deriv (radialMomentCurve s) t)
    (hdM.mono (fun t ht => ht.hasDerivAt.fun_pow (n+1))) hdN
  let v := radialMomentCurve s
  let f := angularDensity ρ s
  let k : ℂ := ((n+1 : ℕ) : ℂ)
  have hk : k ≠ 0 := by unfold k; norm_cast
  have he (t : ℝ) : f t * (k * v t ^ n * deriv v t) = k * (f t * v t ^ n * deriv v t) := by ring
  change (∫ t in -π..π, v t ^ (n+1) * ↑(exp (-ρ*s t) * deriv s t)) =
    -(∫ t in -π..π, f t * (k * v t ^ n * deriv v t)) at h
  simp_rw [he, intervalIntegral.integral_const_mul] at h
  change (2*π*Complex.I)⁻¹ * (∫ t in -π..π, v t ^ (n+1) * ↑(exp (-ρ*s t) * deriv s t)) / k =
    (2*π*Complex.I)⁻¹ * (-(∫ t in -π..π, f t * v t ^ n * deriv v t))
  rw [h, div_eq_iff hk]
  ring

#print axioms angularMoment_div_eq

/-- The Cauchy transform of a parametrized contour and a boundary density. -/
def angularCauchy (v f : ℝ → ℂ) (w : ℂ) : ℂ :=
  (2*π*Complex.I)⁻¹ * ∫ t in -π..π, f t * deriv v t / (v t - w)

private theorem angular_geometric_sum {v f : ℝ → ℂ} {M : ℝ≥0}
    (hv : LipschitzWith M v) (hf : Continuous f)
    {R : ℝ} (hR : ∀ t, ‖v t‖ ≤ R) {w : ℂ} (hw : R < ‖w‖) :
    HasSum (fun n : ℕ => (-(∫ t in -π..π, f t * v t ^ n * deriv v t)) / w^(n+1))
      (∫ t in -π..π, f t * deriv v t / (v t - w)) := by
  let F := fun (n : ℕ) (t : ℝ) => -(f t * v t ^ n * deriv v t) / w^(n+1)
  have hR0 := (norm_nonneg _).trans (hR 0)
  have hw0 := lt_of_le_of_lt hR0 hw
  have hw' := norm_pos_iff.mp hw0
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hf.continuousOn (s := uIcc (-π) π))
  have hB0 := (norm_nonneg _).trans (hB (-π) left_mem_uIcc)
  let b := fun n : ℕ => B * R^n * M / ‖w‖^(n+1)
  have hs : Summable b := by
    have h := (summable_geometric_of_lt_one (div_nonneg hR0 hw0.le)
      ((div_lt_one hw0).mpr hw)).mul_left (B*M/‖w‖)
    refine h.congr (fun n => ?_)
    unfold b
    rw [div_pow, pow_succ]
    ring
  have hi : HasSum (fun n : ℕ => ∫ t in -π..π, F n t)
      (∫ t in -π..π, f t * deriv v t / (v t - w)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
      ?_ ?_ (Eventually.of_forall (fun _ _ => hs)) intervalIntegrable_const ?_
    · intro n
      have hcont := hv.continuous
      have hder := measurable_deriv v
      apply Measurable.aestronglyMeasurable
      unfold F
      exact (((hf.measurable.mul (hcont.measurable.pow_const n)).mul hder).neg).div_const _
    · intro n
      filter_upwards with t ht
      simp only [F,b,norm_div,norm_neg,norm_mul,norm_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul (hB t (uIoc_subset_uIcc ht))
        (pow_le_pow_left₀ (norm_nonneg _) (hR t) _) (by positivity) hB0)
        (norm_deriv_le_of_lipschitz hv) (norm_nonneg _) (by positivity)
    · filter_upwards with t _
      have hlt : ‖v t / w‖ < 1 := by
        rw [norm_div, div_lt_one hw0]
        exact (hR t).trans_lt hw
      have hn : v t - w ≠ 0 :=
        sub_ne_zero.mpr (ne_of_apply_ne norm ((hR t).trans_lt hw).ne)
      have h := (hasSum_geometric_of_norm_lt_one hlt).mul_left (-(f t * deriv v t) / w)
      have he : (-(f t * deriv v t) / w) * (1-v t/w)⁻¹ = f t * deriv v t / (v t-w) := by
        rw [show 1-v t/w = -(v t-w)/w by field_simp; ring]
        field_simp
      rw [he] at h
      apply h.congr_fun
      intro n
      unfold F
      rw [div_pow, pow_succ]
      ring
  simpa only [F, intervalIntegral.integral_div, intervalIntegral.integral_neg] using hi

/-- Equality of the Cauchy integral and Laurent series outside the curve's
largest modulus. This identification requires no excess estimate. -/
theorem angularCauchy_hasSum (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (ρ : ℝ) {R : ℝ} (hR : ∀ t, ‖radialMomentCurve s t‖ ≤ R) {w : ℂ} (hw : R < ‖w‖) :
    HasSum (fun k : ℕ => angularMoment k ρ s / ((k : ℂ) * w^k))
      (angularCauchy (radialMomentCurve s) (angularDensity ρ s) w) := by
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  obtain ⟨N,hN⟩ := (angularDensity_regular hL hb hd ρ).1
  have h := (angular_geometric_sum hM hN.continuous hR hw).mul_left (2*π*Complex.I)⁻¹
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, div_zero, sub_zero]
  apply h.congr_fun
  intro n
  rw [div_mul_eq_div_div, angularMoment_div_eq hL hp hl hb hd]
  ring

#print axioms angularCauchy_hasSum

/-- On both complementary sides of a Lipschitz contour, the Cauchy
transform is holomorphic. No Jordan curve theorem is needed here. -/
theorem angularCauchy_analyticOnNhd {v f : ℝ → ℂ} {M : ℝ≥0}
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π)) (hf : Continuous f) :
    AnalyticOnNhd ℂ (angularCauchy v f) (range v)ᶜ := by
  have hc := hv.continuous
  have ho := (hp.compact_of_continuous (by positivity) hc).isClosed.isOpen_compl
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro w hw
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho w hw
  have hsep (t : ℝ) {z : ℂ} (hz : z ∈ Metric.ball w (r/2)) : r/2 ≤ ‖v t - z‖ := by
    have htw : r ≤ dist (v t) w :=
      le_of_not_gt (fun h => hr' (Metric.mem_ball.mpr h) (mem_range_self t))
    rw [← dist_eq_norm]
    linarith [dist_triangle (v t) z w, Metric.mem_ball.mp hz]
  let F := fun (z : ℂ) (t : ℝ) => f t * deriv v t / (v t - z)
  let D := fun (z : ℂ) (t : ℝ) => f t * deriv v t / (v t - z)^2
  have hF (z : ℂ) : Measurable (F z) :=
    (hf.measurable.mul (measurable_deriv v)).div (hc.measurable.sub_const z)
  have hD (z : ℂ) : Measurable (D z) :=
    (hf.measurable.mul (measurable_deriv v)).div ((hc.measurable.sub_const z).pow_const 2)
  have hI : IntervalIntegrable (F w) volume (-π) π := by
    refine ((show Continuous (fun t => ‖f t‖ * (M : ℝ) / (r/2)) by fun_prop).intervalIntegrable
      _ _).mono_fun' (hF w).aestronglyMeasurable ?_
    filter_upwards with t
    simp only [F, norm_div, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hv) (norm_nonneg _))
      (by positivity) (hsep t (Metric.mem_ball_self (by positivity)))
  have hbound : ∀ᵐ t : ℝ, t ∈ uIoc (-π) π → ∀ z ∈ Metric.ball w (r/2),
      ‖D z t‖ ≤ ‖f t‖ * (M : ℝ) / (r/2)^2 := by
    filter_upwards with t _ z hz
    simp only [D, norm_div, norm_mul, norm_pow]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hv) (norm_nonneg _))
      (by positivity) (pow_le_pow_left₀ (by positivity) (hsep t hz) _)
  have hdiff : ∀ᵐ t : ℝ, t ∈ uIoc (-π) π → ∀ z ∈ Metric.ball w (r/2),
      HasDerivAt (fun z => F z t) (D z t) z := by
    filter_upwards with t _ z hz
    have hz' : v t-z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsep t hz))
    simpa [F,D,Pi.div_def] using (hasDerivAt_const z (f t * deriv v t)).div
      ((hasDerivAt_id' z).const_sub (v t)) hz'
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w (show 0 < r/2 by positivity))
    (Eventually.of_forall (fun z => (hF z).aestronglyMeasurable))
    hI (hD w).aestronglyMeasurable hbound
    ((show Continuous (fun t => ‖f t‖ * (M : ℝ) / (r/2)^2) by fun_prop).intervalIntegrable _ _)
    hdiff).2
  exact (h.const_mul (2*π*Complex.I)⁻¹).differentiableAt.differentiableWithinAt

#print axioms angularCauchy_analyticOnNhd

theorem radialMomentCurve_eq_circleMap (s : ℝ → ℝ) (θ : ℝ) :
    radialMomentCurve s θ = circleMap 0 ‖radialMomentCurve s θ‖ θ := by
  unfold radialMomentCurve
  rw [circleMap_zero, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg (by positivity), one_mul, mul_comm]

/-- Each open ray meets the contour only at its assigned radius. -/
theorem radialMomentCurve_ray (hp : Function.Periodic s (2*π)) (θ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    circleMap 0 R θ ∈ range (radialMomentCurve s) ↔ R = ‖radialMomentCurve s θ‖ := by
  constructor
  · rintro ⟨t,ht⟩
    have htR : ‖radialMomentCurve s t‖ = R := by
      rw [ht, norm_circleMap_zero, abs_of_pos hR]
    rw [radialMomentCurve_eq_circleMap s t, htR, circleMap_zero, circleMap_zero] at ht
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hR' ht)
    have hθ : t = θ + n • (2*π) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn, Complex.ofReal_add, Complex.ofReal_zsmul, zsmul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [hθ, (radialMomentCurve_periodic hp).zsmul n θ] at htR
    exact htR.symm
  · rintro rfl
    exact ⟨θ, radialMomentCurve_eq_circleMap s θ⟩

/-- Analytic continuation on the full common exterior, proved ray by ray
by the identity theorem. There is no uniform smallness assumption on s. -/
theorem HasRadialMask.angular_cauchy_continuation (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 < l)
    (hs : ∀ t, l ≤ κ * r t^2) (hC : 0 ≤ C)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t)
    (θ : ℝ) {R : ℝ} (hγ : exp (-(critical-(1-l)/2)) < R)
    (hR : ‖radialMomentCurve (fun t => κ*r t^2) θ‖ < R) :
    angularCauchy (radialMomentCurve (fun t => κ*r t^2)) (angularDensity ρ (fun t => κ*r t^2))
      (circleMap 0 R θ) = angularLaurent ρ (fun t => κ*r t^2) (circleMap 0 R θ) := by
  let s := fun t => κ*r t^2
  let v := radialMomentCurve s
  let f := angularDensity ρ s
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l U := ⟨hs t, hU (mem_range_self t)⟩
  obtain ⟨M,hM⟩ := (radialMomentCurve_regular hL hl hb hd).1
  obtain ⟨N,hN⟩ := (angularDensity_regular hL hb hd ρ).1
  have hP := radialMomentCurve_periodic hp
  have hA := angularCauchy_analyticOnNhd hM hP hN.continuous
  have hS (w : ℂ) := hr.angular_laurent (w := w) hK hc hκ hρ hl.le hs hC hE hL hd
  let ray := fun a : ℝ => circleMap 0 a θ
  let T := ray '' Ici R
  have hT : IsPreconnected T := isPreconnected_Ici.image ray
    (show Continuous ray by unfold ray circleMap; fun_prop).continuousOn
  have hR0 := lt_trans (exp_pos _) hγ
  have hnorm (a : ℝ) (ha : R ≤ a) : ‖ray a‖ = a := by
    rw [show ray a = circleMap 0 a θ by rfl, norm_circleMap_zero, abs_of_pos (hR0.trans_le ha)]
  have h1 : AnalyticOnNhd ℂ (angularCauchy v f) T := by
    rintro _ ⟨a, ha, rfl⟩
    exact hA _ (fun hz => (hR.trans_le ha).ne'
      ((radialMomentCurve_ray hp θ (hR0.trans_le ha)).mp hz))
  have h2 : AnalyticOnNhd ℂ (angularLaurent ρ s) T := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hS (ray a) (by rw [hnorm a ha]; exact hγ.trans_le ha)).1
  obtain ⟨B,hB⟩ := (hP.compact_of_continuous (by positivity) hM.continuous).isBounded.exists_norm_le
  obtain ⟨b,hb'⟩ := exists_gt (max B R)
  have hlarge : max B R < ‖ray b‖ := by rw [hnorm _ ((le_max_right _ _).trans hb'.le)]; exact hb'
  have he : angularCauchy v f =ᶠ[𝓝 (ray b)] angularLaurent ρ s := by
    filter_upwards [(continuous_norm.continuousAt).eventually (lt_mem_nhds hlarge)] with z hz
    exact (angularCauchy_hasSum hL hp hl hb hd ρ (fun t => hB _ (mem_range_self t))
      ((le_max_left _ _).trans_lt hz)).unique
      (hS z (hγ.trans ((le_max_right _ _).trans_lt hz))).2
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hT
    ⟨b, (le_max_right _ _).trans hb'.le, rfl⟩ he ⟨R, self_mem_Ici, rfl⟩

#print axioms HasRadialMask.angular_cauchy_continuation
end Wigner.Oval
end
