module
public import OvalAngularInteriorDerivative
public import OvalConvexNoCorner

@[expose] public section

/-! The derivative of the actual interior jump at every point above the
strict continuation threshold for the original compact convex mask. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {a ρ : ℝ}

/-- Local first derivatives of the density and radial moment curve. The
rotated contour velocity has positive imaginary part, even if s'(a)=0. -/
theorem angular_profile_derivatives (h : ContDiffAt ℝ 1 s a) (hs : 0 < s a) (ρ : ℝ) :
    ContinuousAt (deriv (angularDensity ρ s)) a ∧
    HasDerivAt (angularDensity ρ s) ↑(exp (-ρ*s a) * deriv s a) a ∧
    ContinuousAt (deriv (radialMomentCurve s)) a ∧
    DifferentiableAt ℝ (radialMomentCurve s) a ∧
    deriv (radialMomentCurve s) a ≠ 0 := by
  let w := fun y : ℝ => exp (-ρ*y)
  let P := fun y => ∫ u in 1..y, w u
  have hw : Continuous w := by unfold w; fun_prop
  have hP (y : ℝ) : HasDerivAt P (w y) y :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hd (t : ℝ) (ht : DifferentiableAt ℝ s t) :
      HasDerivAt (angularDensity ρ s) ↑(w (s t)*deriv s t) t :=
    ((hP _).comp t ht.hasDerivAt).ofReal_comp
  have hc : ContinuousAt (deriv s) a :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hf : ContinuousAt (deriv (angularDensity ρ s)) a := by
    have hg : ContinuousAt (fun t => (↑(w (s t)*deriv s t) : ℂ)) a :=
      Complex.continuous_ofReal.continuousAt.comp
        ((hw.continuousAt.comp h.continuousAt).mul hc)
    apply hg.congr_of_eventuallyEq
    filter_upwards [h.eventually (by simp)] with t ht
    exact (hd t (ht.differentiableAt one_ne_zero)).deriv
  let u := fun t => √(s t) * exp (1-s t)
  have hu : ContDiffAt ℝ 1 u a := (h.sqrt hs.ne').mul ((contDiffAt_const.sub h).exp)
  have hv : ContDiffAt ℝ 1 (radialMomentCurve s) a := by
    have he : ContDiffAt ℝ 1 (fun t : ℝ => Complex.exp (t*Complex.I)) a :=
      (Complex.ofRealCLM.contDiff.contDiffAt.mul (contDiffAt_const (c := Complex.I))).cexp
    exact he.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp a hu)
  have ha := h.differentiableAt one_ne_zero
  refine ⟨hf,hd a ha,(hv.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const,
    hv.differentiableAt one_ne_zero,?_⟩
  have hE := (((hasDerivAt_id' a).ofReal_comp).mul_const Complex.I).cexp
  have hD : HasDerivAt (radialMomentCurve s)
      (Complex.exp (a*Complex.I) * (Complex.I * ↑(u a) + ↑(deriv u a))) a := by
    have h' := hE.fun_mul (hu.differentiableAt one_ne_zero).hasDerivAt.ofReal_comp
    rw [Complex.ofReal_one,one_mul] at h'
    rw [mul_add,← mul_assoc]
    exact h'
  rw [hD.deriv]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  intro he
  have hi := congrArg Complex.im he
  have hu' : 0 < u a := mul_pos (Real.sqrt_pos.mpr hs) (exp_pos _)
  simp at hi
  exact hu'.ne' hi

variable {K : Set ℂ} {r : ℝ → ℝ} {κ l D : ℝ}

/-- The derivative of the interior Cauchy integral minus the Laurent
continuation converges along the full interior filter at every eligible
angle. All regularity inputs follow from the convex mask and the estimate. -/
theorem HasRadialMask.convex_interior_deriv (hr : HasRadialMask K r)
    (hK : IsCompact K) (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2)
    (hl : 0 < l) (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (ha : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) a‖) :
    let s := fun t => κ*r t^2
    let v := radialMomentCurve s
    Tendsto (deriv (angularCauchy v (angularDensity ρ s) - angularLaurent ρ s))
      (𝓝[angularInterior s] (v a)) (𝓝 (↑(exp (-ρ*s a) * deriv s a) / deriv v a)) := by
  let s := fun t => κ*r t^2
  let v := radialMomentCurve s
  let f := angularDensity ρ s
  have hi := hr.nhds_zero_of_lower hK hκ hl hs
  obtain ⟨hcr,L,hL,hd⟩ := hr.convex_profile_regular hK hc hi hκ
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l U := ⟨hs t, hU (mem_range_self t)⟩
  obtain ⟨⟨N,hN⟩,hdf⟩ := angularDensity_regular hL hb hd ρ
  have hq : Function.Periodic f (2*π) :=
    hp.comp (fun y => (↑(∫ u in 1..y, exp (-ρ*u)) : ℂ))
  have hS := (hr.convex_contDiffAt hK hc hκ hρ hl hs hD hE ha).1
  obtain ⟨hf,hfa,hv,_,hne⟩ := angular_profile_derivatives hS (hl.trans_le (hs a)) ρ
  have hV (w : ℂ) (hw : exp (-(critical-(1-l)/2)) < ‖w‖) :
      AnalyticAt ℂ (angularLaurent ρ s) w :=
    (hr.angular_laurent hK hcr hκ hρ hl.le hs hD hE hL hd hw).1
  have hlim := angularCauchy_deriv_interior_limit hL hp hl hb hd hN hq
    (hdf.mono (fun _ h => h.differentiableAt)) hf hv hne hV
    (fun θ _ hR hR' => hr.angular_cauchy_continuation hK hcr hκ hρ hl hs hD hE hL hd θ hR hR') ha
  rw [hfa.deriv] at hlim
  exact hlim

/-- A single representative J carries the continuous trace, interior
holomorphy and the full limit of its holomorphic derivative at every
angle on the strict arc. -/
theorem HasRadialMask.convex_jump_deriv (hr : HasRadialMask K r)
    (hK : IsCompact K) (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2)
    (hl : 1/2 < l) (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k)) :
    let s := fun t => κ*r t^2
    let v := radialMomentCurve s
    let δ := exp (-(critical-(1-l)/2))
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (angularInterior s ∩ {w | δ < ‖w‖}) ∧
      EqOn J (angularCauchy v (angularDensity ρ s) - angularLaurent ρ s) (angularInterior s) ∧
      ∀ θ, δ < ‖v θ‖ →
        ContinuousAt J (v θ) ∧ J (v θ) = angularDensity ρ s θ ∧
        Tendsto (deriv J) (𝓝[angularInterior s] (v θ))
          (𝓝 (↑(exp (-ρ*s θ) * deriv s θ) / deriv v θ)) := by
  let s := fun t => κ*r t^2
  have hl0 := lt_trans (by norm_num : (0:ℝ) < 1/2) hl
  have hi := hr.nhds_zero_of_lower hK hκ hl0 hs
  obtain ⟨hcr,L,hL,hd⟩ := hr.convex_profile_regular hK hc hi hκ
  have hp : Function.Periodic s (2*π) := hr.periodic.comp (fun x => κ*x^2)
  obtain ⟨U,hU⟩ := (hp.compact_of_continuous (by positivity) hL.continuous).bddAbove
  have hb (t) : s t ∈ Icc l U := ⟨hs t,hU (mem_range_self t)⟩
  have ho := angularInterior_open hL hp hl0 hb hd
  obtain ⟨J,hJ,he,hb'⟩ := hr.angular_jump hK hcr hκ hρ hl hs hD hE hL hd
  refine ⟨J,hJ,he,fun θ hθ => ⟨(hb' θ hθ).1,(hb' θ hθ).2,?_⟩⟩
  apply (hr.convex_interior_deriv hK hc hκ hρ hl0 hs hD hE hθ).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ho.mem_nhds hw] with z hz
  exact (he hz).symm

#print axioms angular_profile_derivatives
#print axioms HasRadialMask.convex_interior_deriv
#print axioms HasRadialMask.convex_jump_deriv
end Wigner.Oval
end
