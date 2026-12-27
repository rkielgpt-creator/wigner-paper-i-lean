module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import OvalAngularLaurent

@[expose] public section

/-! The normalized winding integral on both sides of a radial Lipschitz curve.
Use a periodic logarithm after dividing by the angular exponential inside
the curve or by a fixed direction outside. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

private theorem angular_integral_periodic_diff {Z G : ℝ → ℂ} {M : ℝ≥0} {c : ℂ}
    (hp : Function.Periodic Z (2*π)) (hl : LipschitzWith M Z)
    (hd : ∀ᵐ t, HasDerivAt Z (G t - c) t)
    (hi : IntervalIntegrable G volume (-π) π) :
    (∫ t in -π..π, G t) = (2*π:ℂ) * c := by
  let D := fun h t : ℝ => h⁻¹ • (Z (t+h) - Z t)
  have hc := hl.continuous
  have hZ (h : ℝ) : (∫ t in -π..π, D h t) = 0 := by
    have he := hp.intervalIntegral_add_eq (-π+h) (-π)
    rw [show -π+h+2*π = π+h by ring, show -π+2*π = π by ring,
      ← intervalIntegral.integral_comp_add_right] at he
    unfold D
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      ((show Continuous (fun t => Z (t+h)) by fun_prop).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), he, sub_self, smul_zero]
  have hD : Tendsto (fun h => ∫ t in -π..π, D h t) (𝓝[≠] 0)
      (𝓝 (∫ t in -π..π, G t - c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (M : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall (fun h =>
        (show Continuous (D h) by unfold D; fun_prop).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      filter_upwards with t _
      simp only [D,norm_smul,norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hh'),mul_comm ‖h‖]
      simpa using hl.norm_sub_le (t+h) t
    · filter_upwards [hd] with t ht _
      exact ht.tendsto_slope_zero
  simp_rw [hZ] at hD
  have he := tendsto_nhds_unique hD tendsto_const_nhds
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    show π - -π = 2*π by ring, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at he
  exact sub_eq_zero.mp he

private theorem angular_winding {v E : ℝ → ℂ} {M L : ℝ≥0} {w c : ℂ}
    (hv : LipschitzWith M v) (hp : Function.Periodic v (2*π))
    (hdv : ∀ᵐ t, DifferentiableAt ℝ v t) (hE : LipschitzWith L E)
    (hpE : Function.Periodic E (2*π)) (hE0 : ∀ t, E t ≠ 0)
    (hdE : ∀ t, HasDerivAt E (c * E t) t)
    (hslit : ∀ t, (v t-w) / E t ∈ Complex.slitPlane) :
    (∫ t in -π..π, deriv v t / (v t-w)) = (2*π:ℂ) * c := by
  let p := fun t => (v t, E t)
  let F := fun q : ℂ × ℂ => Complex.log ((q.1-w)/q.2)
  have hpp : Function.Periodic p (2*π) := by intro t; simp only [p,hp t,hpE t]
  have hlp : LipschitzWith (max M L) p := hv.prodMk hE
  have hlF : LocallyLipschitzOn (range p) F := by
    rintro _ ⟨t, rfl⟩
    have h : ContDiffAt ℂ 1 F (p t) := by
      have h' : ContDiffAt ℂ 1 (fun q : ℂ × ℂ => (q.1-w)/q.2) (p t) :=
        (contDiffAt_fst.sub contDiffAt_const).div contDiffAt_snd (hE0 t)
      exact (Complex.contDiffAt_log (hslit t)).comp (f := fun q : ℂ × ℂ => (q.1-w)/q.2) (p t) h'
    obtain ⟨N,A,hA,hN⟩ := h.exists_lipschitzOnWith
    exact ⟨N,A,nhdsWithin_le_nhds hA,hN⟩
  obtain ⟨N,hN⟩ := hlF.exists_lipschitzOnWith_of_compact
    (hpp.compact_of_continuous (by positivity) hlp.continuous)
  have hl := lipschitzOnWith_univ.mp
    (hN.comp hlp.lipschitzOnWith (fun t _ => mem_range_self t))
  have h0 (t) : v t - w ≠ 0 := left_ne_zero_of_mul (by
    rw [← div_eq_mul_inv]
    exact Complex.slitPlane_ne_zero (hslit t))
  apply angular_integral_periodic_diff (hpp.comp F) hl
  · filter_upwards [hdv] with t ht
    have hd := (((ht.hasDerivAt.sub_const w).div (hdE t) (hE0 t)).clog_real (hslit t))
    have he : (deriv v t * E t - (v t - w) * (c * E t)) / E t^2 / ((v t-w) / E t) =
        deriv v t / (v t-w) - c := by
      field_simp [hE0 t,h0 t]
    rw [← he]
    exact hd
  · have hi : IntervalIntegrable (deriv v) volume (-π) π :=
      (intervalIntegrable_const (c := (M:ℝ))).mono_fun' (measurable_deriv v).aestronglyMeasurable
        (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hv))
    have hu : Continuous (fun t => (v t - w)⁻¹) :=
      (hv.continuous.sub continuous_const).inv₀ h0
    simpa only [div_eq_mul_inv] using hi.mul_continuousOn hu.continuousOn


private theorem angular_slit {v w E : ℂ} (hE : E ≠ 0)
    (h : ∀ a : ℝ, 0 ≤ a → w ≠ v + a*E) : (v-w)/E ∈ Complex.slitPlane := by
  by_contra hn
  let z := (v-w)/E
  have hl : ¬(0 < z.re ∨ z.im ≠ 0) := hn
  push Not at hl
  have hz : (↑z.re : ℂ) = z := Complex.ext (by simp) (by simp [hl.2])
  apply h (-z.re) (neg_nonneg.mpr hl.1)
  rw [Complex.ofReal_neg, hz, neg_mul, show z * E = v-w from div_mul_cancel₀ _ hE]
  ring

variable {s : ℝ → ℝ} {l U : ℝ} {L : ℝ≥0}

theorem radialMomentCurve_norm_pos (hs : ∀ t, 0 < s t) (t : ℝ) : 0 < ‖radialMomentCurve s t‖ := by
  rw [radialMomentCurve, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg (by positivity), one_mul]
  exact mul_pos (Real.sqrt_pos.mpr (hs t)) (exp_pos _)

/-- The Cauchy integral of the constant density is zero on every exterior ray. -/
theorem angularCauchy_one_outer (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (θ : ℝ) {R : ℝ} (hR : ‖radialMomentCurve s θ‖ < R) :
    angularCauchy (radialMomentCurve s) (fun _ => 1) (circleMap 0 R θ) = 0 := by
  let v := radialMomentCurve s
  let E := fun _ : ℝ => -Complex.exp (θ*Complex.I)
  obtain ⟨⟨M,hM⟩,hdM⟩ := radialMomentCurve_regular hL hl hb hd
  have hpE : Function.Periodic E (2*π) := fun _ => rfl
  have hE : LipschitzWith 0 E := by
    rw [lipschitzWith_iff_norm_sub_le]
    simp [E]
  have hE0 (t) : E t ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hdE (t) : HasDerivAt E (0 * E t) t := by rw [zero_mul]; exact hasDerivAt_const t _
  have hslit (t) : (v t - circleMap 0 R θ) / E t ∈ Complex.slitPlane := by
    apply angular_slit (hE0 t)
    intro a ha he
    have haR : 0 < R + a := by linarith [norm_nonneg (radialMomentCurve s θ)]
    have hz : circleMap 0 (R+a) θ ∈ range v := by
      refine ⟨t,?_⟩
      rw [circleMap_zero, Complex.ofReal_add, add_mul, ← circleMap_zero, he]
      unfold E
      ring
    have h := (radialMomentCurve_ray hp θ haR).mp hz
    linarith
  have h := angular_winding hM (radialMomentCurve_periodic hp) hdM hE hpE hE0 hdE hslit
  simp only [angularCauchy,one_mul,h,mul_zero]

/-- The Cauchy integral of the constant density is one on every interior ray. -/
theorem angularCauchy_one_inner (hL : LipschitzWith L s) (hp : Function.Periodic s (2*π))
    (hl : 0 < l) (hb : ∀ t, s t ∈ Icc l U) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (θ : ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < ‖radialMomentCurve s θ‖) :
    angularCauchy (radialMomentCurve s) (fun _ => 1) (circleMap 0 R θ) = 1 := by
  let v := radialMomentCurve s
  let E := fun t : ℝ => Complex.exp (t*Complex.I)
  obtain ⟨⟨M,hM⟩,hdM⟩ := radialMomentCurve_regular hL hl hb hd
  have hpE : Function.Periodic E (2*π) := by
    intro t
    simp only [E,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hE0 (t) : E t ≠ 0 := Complex.exp_ne_zero _
  have hdE (t) : HasDerivAt E (Complex.I * E t) t := by
    rw [mul_comm Complex.I]
    simpa only [E, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  have hE : LipschitzWith 1 E := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hdE t).differentiableAt)
    intro t
    rw [← NNReal.coe_le_coe, (hdE t).deriv]
    simp [E]
  have hslit (t) : (v t - circleMap 0 R θ) / E t ∈ Complex.slitPlane := by
    apply angular_slit (hE0 t)
    intro a ha he
    have ht : 0 < ‖v t‖ := radialMomentCurve_norm_pos (fun u => hl.trans_le (hb u).1) t
    have he' : circleMap 0 R θ = circleMap 0 (‖v t‖+a) t := by
      rw [he, circleMap_zero, Complex.ofReal_add, add_mul, ← circleMap_zero ‖v t‖ t,
        ← radialMomentCurve_eq_circleMap s t]
    have hRt := congrArg norm he'
    rw [norm_circleMap_zero, norm_circleMap_zero, abs_of_nonneg hR0,
      abs_of_pos (by positivity)] at hRt
    rw [hRt, circleMap_zero, circleMap_zero] at he'
    have hne : (↑(‖v t‖+a) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ‖v t‖+a by positivity).ne'
    have hdir := mul_left_cancel₀ hne he'
    have hz : circleMap 0 ‖v t‖ θ ∈ range v := by
      refine ⟨t,?_⟩
      rw [circleMap_zero, hdir, ← circleMap_zero]
      exact radialMomentCurve_eq_circleMap s t
    have h := (radialMomentCurve_ray hp θ ht).mp hz
    linarith
  have h := angular_winding hM (radialMomentCurve_periodic hp) hdM hE hpE hE0 hdE hslit
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [angularCauchy,one_mul,h]
  field_simp

#print axioms angularCauchy_one_inner
#print axioms angularCauchy_one_outer
end Wigner.Oval
end
