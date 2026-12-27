module
public import OvalConvexInteriorDerivative

@[expose] public section

/-! One pair of holomorphic coordinates at a strict continuation point.
Its derivatives have limits along arbitrary interior approaches to every
point of a common boundary arc. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

variable {s : ℝ → ℝ} {a θ ρ : ℝ} {S J : ℂ → ℂ} {w d : ℂ}

/-- Differentiate the density identity on the real line. This also covers
ρ = 0 and gives a formula independent of the choice of profile. -/
theorem angularInverse_hasDerivAt (ρ : ℝ) (s : ℝ → ℝ) (θ : ℝ) :
    HasDerivAt (angularInverse ρ) (↑(exp (-ρ*s θ)) : ℂ)⁻¹ (angularDensity ρ s θ) := by
  let w := fun y : ℝ => exp (-ρ*y)
  have hw : Continuous w := by unfold w; fun_prop
  have hP : HasDerivAt (angularDensity ρ id) (↑(w (s θ)) : ℂ) (s θ) :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 1 (s θ))
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).ofReal_comp
  have hA := (angularInverse_analytic ρ s θ).differentiableAt.hasDerivAt
  have hc := hA.comp_of_eq (s θ) hP rfl
  have he : angularInverse ρ ∘ angularDensity ρ id = Complex.ofReal :=
    funext fun t => angularInverse_density ρ id t
  rw [he] at hc
  have h1 : deriv (angularInverse ρ) (angularDensity ρ s θ) * (↑(w (s θ)) : ℂ) = 1 := by
    simpa only [Complex.ofReal_one] using hc.unique (hasDerivAt_id' (s θ)).ofReal_comp
  have h2 := eq_inv_of_mul_eq_one_left h1
  rw [← h2]
  exact hA

/-- The local angle chart uses a rotated principal logarithm. Its
derivative does not depend on which rotation centers the chart. -/
theorem angularLift_hasDerivAt (hS : HasDerivAt S d w) (hs : S w ∈ Complex.slitPlane)
    (hw : w * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane) :
    HasDerivAt (angularLift S a) ((w⁻¹ - (d / S w / 2 - d)) / Complex.I) w := by
  let b := Complex.exp (-(a*Complex.I))
  have h₁ := ((hasDerivAt_id' w).mul_const b).clog hw
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have he : 1*b / (w*b) = w⁻¹ := by field_simp
  rw [he] at h₁
  rw [sub_eq_add_neg (d / S w / 2)]
  exact ((h₁.fun_sub (((hS.clog hs).div_const 2).fun_add (hS.const_sub 1))).div_const
    Complex.I).const_add (a:ℂ)

#print axioms angularInverse_hasDerivAt
#print axioms angularLift_hasDerivAt

private theorem angular_rotated_contour (hs : 0 < s θ) (a : ℝ) :
    radialMomentCurve s θ * Complex.exp (-(a*Complex.I)) =
      Complex.exp (↑(log (s θ) / 2 + (1-s θ)) + (θ-a)*Complex.I) := by
  have he : exp (log (s θ)/2 + (1-s θ)) = √(s θ)*exp (1-s θ) := by
    rw [exp_add,exp_half,exp_log hs]
  rw [radialMomentCurve,← he,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

private theorem angular_lifted_contour (hs : 0 < s θ) (hθ : θ ∈ Ioo (a-π) (a+π)) :
    (a:ℂ) + (Complex.log (radialMomentCurve s θ * Complex.exp (-(a*Complex.I))) -
      (Complex.log ↑(s θ) / 2 + (1-↑(s θ)))) / Complex.I = ↑θ := by
  have hi : ((↑(log (s θ)/2 + (1-s θ)) : ℂ) + (θ-a)*Complex.I).im = θ - a := by simp
  rw [angular_rotated_contour hs, Complex.log_exp (by rw [hi]; linarith [hθ.1])
      (by rw [hi]; linarith [hθ.2]),← Complex.ofReal_log hs.le]
  push_cast
  field_simp
  ring

/-- Differentiate the real identity of the angle along the parametrized
contour and divide by its nonzero complex velocity. -/
private theorem angularLift_boundary_slope (hs : ∀ t, 0 < s t)
    (hds : DifferentiableAt ℝ s θ) (hdv : DifferentiableAt ℝ (radialMomentCurve s) θ)
    (hne : deriv (radialMomentCurve s) θ ≠ 0)
    (hθ : θ ∈ Ioo (a-π) (a+π))
    (hw : radialMomentCurve s θ * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane) :
    let v := radialMomentCurve s
    let D := (↑(deriv s θ) : ℂ) / deriv v θ
    ((v θ)⁻¹ - (D / ↑(s θ) / 2 - D)) / Complex.I = (deriv v θ)⁻¹ := by
  let v := radialMomentCurve s
  let b := Complex.exp (-(a*Complex.I))
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have h₁ := (hdv.hasDerivAt.mul_const b).clog_real hw
  rw [mul_div_mul_right _ _ hb] at h₁
  have hslit : (↑(s θ) : ℂ) ∈ Complex.slitPlane := Or.inl (hs θ)
  have h₂ := hds.hasDerivAt.ofReal_comp
  have h₃ := ((h₁.fun_sub (((h₂.clog_real hslit).div_const 2).fun_add
    (h₂.const_sub 1))).div_const Complex.I).const_add (a:ℂ)
  have h₄ := h₃.congr_of_eventuallyEq (f₁ := Complex.ofReal) (by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact (angular_lifted_contour (hs t) ht).symm)
  have he := h₄.unique (hasDerivAt_id' θ).ofReal_comp
  rw [Complex.ofReal_one] at he
  dsimp only
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel₀ hne,← he]
  have hv : v θ ≠ 0 := norm_pos_iff.mp (radialMomentCurve_norm_pos hs θ)
  have hs' : (↑(s θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs θ).ne'
  unfold v at hv
  field_simp
  ring

/-- Recover the profile derivative from the interior derivative of the
jump by the chain rule and continuity of the inverse derivative. -/
theorem angularInverse_deriv_limit {δ : ℝ}
    (hJ : AnalyticOnNhd ℂ J (angularInterior s ∩ {z | δ < ‖z‖}))
    (hθ : δ < ‖radialMomentCurve s θ‖)
    (hc : ContinuousAt J (radialMomentCurve s θ))
    (he : J (radialMomentCurve s θ) = angularDensity ρ s θ)
    (hd : Tendsto (deriv J) (𝓝[angularInterior s] (radialMomentCurve s θ))
      (𝓝 (↑(exp (-ρ*s θ) * deriv s θ) / deriv (radialMomentCurve s) θ))) :
    let v := radialMomentCurve s
    let S := angularInverse ρ ∘ J
    ContinuousAt S (v θ) ∧ S (v θ) = ↑(s θ) ∧
      (∀ᶠ z in 𝓝 (v θ), z ∈ angularInterior s → AnalyticAt ℂ S z) ∧
      Tendsto (deriv S) (𝓝[angularInterior s] (v θ)) (𝓝 (↑(deriv s θ) / deriv v θ)) := by
  let v := radialMomentCurve s
  let S := angularInverse ρ ∘ J
  have hA : AnalyticAt ℂ (angularInverse ρ) (J (v θ)) := by
    rw [he]
    exact angularInverse_analytic ρ s θ
  have ht := hc.tendsto.eventually hA.eventually_analyticAt
  have hδ := (continuous_norm.tendsto (v θ)).eventually (lt_mem_nhds hθ)
  refine ⟨hA.continuousAt.comp hc,?_,?_,?_⟩
  · rw [Function.comp_apply,he,angularInverse_density]
  · filter_upwards [ht,hδ] with z hz hz' hz''
    exact hz.comp (hJ z ⟨hz'',hz'⟩)
  · have hi := (hA.deriv.continuousAt.tendsto.comp hc.tendsto).mono_left
      (nhdsWithin_le_nhds (s := angularInterior s))
    have hlim := hi.mul hd
    have hne : (↑(exp (-ρ*s θ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
    rw [he,(angularInverse_hasDerivAt ρ s θ).deriv,Complex.ofReal_mul,← mul_div_assoc,
      inv_mul_cancel_left₀ hne] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds,
      hδ.filter_mono nhdsWithin_le_nhds] with z hz hz' hz''
    exact (deriv_comp z hz'.differentiableAt (hJ z ⟨hz,hz''⟩).differentiableAt).symm

#print axioms angularInverse_deriv_limit

private theorem angularLift_analytic_of_slit (hS : AnalyticAt ℂ S w)
    (hs : S w ∈ Complex.slitPlane)
    (hw : w * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (angularLift S a) w := by
  have hlog : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    (show DifferentiableOn ℂ Complex.log Complex.slitPlane from
      fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt).analyticOnNhd
        Complex.isOpen_slitPlane
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hg : AnalyticAt ℂ g w := analyticAt_id.fun_mul analyticAt_const
  have hl : AnalyticAt ℂ (fun z => Complex.log (g z)) w := (hlog _ hw).comp (f := g) hg
  have hm : AnalyticAt ℂ (fun z => Complex.log (S z)) w := (hlog _ hs).comp hS
  exact analyticAt_const.fun_add ((hl.fun_sub
    (hm.div_const.fun_add (analyticAt_const.fun_sub hS))).div_const)

/-- The angle derivative has the reciprocal contour velocity as its
limit, even at a stationary point of the squared radial profile. -/
theorem angularLift_deriv_limit (hs : ∀ t, 0 < s t)
    (hds : DifferentiableAt ℝ s θ) (hdv : DifferentiableAt ℝ (radialMomentCurve s) θ)
    (hne : deriv (radialMomentCurve s) θ ≠ 0)
    (hθ : θ ∈ Ioo (a-π) (a+π))
    (hw : radialMomentCurve s θ * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane)
    (hc : ContinuousAt S (radialMomentCurve s θ))
    (he : S (radialMomentCurve s θ) = ↑(s θ))
    (ha : ∀ᶠ z in 𝓝 (radialMomentCurve s θ), z ∈ angularInterior s → AnalyticAt ℂ S z)
    (hd : Tendsto (deriv S) (𝓝[angularInterior s] (radialMomentCurve s θ))
      (𝓝 (↑(deriv s θ) / deriv (radialMomentCurve s) θ))) :
    let v := radialMomentCurve s
    let A := angularLift S a
    ContinuousAt A (v θ) ∧ A (v θ) = ↑θ ∧
      (∀ᶠ z in 𝓝 (v θ), z ∈ angularInterior s → AnalyticAt ℂ A z) ∧
      Tendsto (deriv A) (𝓝[angularInterior s] (v θ)) (𝓝 (deriv v θ)⁻¹) := by
  let v := radialMomentCurve s
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hg : Continuous g := by unfold g; fun_prop
  have hslit : S (v θ) ∈ Complex.slitPlane := by
    rw [he]
    exact Or.inl (hs θ)
  have hgs : ∀ᶠ z in 𝓝 (v θ), g z ∈ Complex.slitPlane :=
    hg.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hw)
  have hss : ∀ᶠ z in 𝓝 (v θ), S z ∈ Complex.slitPlane :=
    hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)
  refine ⟨?_,?_,?_,?_⟩
  · exact continuousAt_const.fun_add (((hg.continuousAt.clog hw).fun_sub
      (((hc.clog hslit).div_const 2).fun_add (continuousAt_const.fun_sub hc))).div_const _)
  · unfold angularLift
    rw [he]
    exact angular_lifted_contour (hs θ) hθ
  · filter_upwards [ha,hss,hgs] with z hz hz' hz'' hi
    exact angularLift_analytic_of_slit (hz hi) hz' hz''
  · have hv : v θ ≠ 0 := norm_pos_iff.mp (radialMomentCurve_norm_pos hs θ)
    have ht : Tendsto id (𝓝[angularInterior s] (v θ)) (𝓝 (v θ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hq := (hd.div (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (Complex.slitPlane_ne_zero hslit)).div_const 2
    have hlim := ((ht.inv₀ hv).sub (hq.sub hd)).div_const Complex.I
    rw [he,angularLift_boundary_slope hs hds hdv hne hθ hw] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
      hss.filter_mono nhdsWithin_le_nhds,hgs.filter_mono nhdsWithin_le_nhds] with z hz hi hs' hw'
    exact (angularLift_hasDerivAt (hi hz).differentiableAt.hasDerivAt hs' hw').deriv.symm

#print axioms angularLift_deriv_limit

variable {K : Set ℂ} {r : ℝ → ℝ} {κ l D : ℝ}

/-- A single pair of interior coordinates works throughout a boundary
arc about a. The angle coordinate has nonzero derivative at all nearby
interior points, with a nonzero limiting value at every point of the arc. -/
theorem HasRadialMask.convex_derivative_coordinates (hr : HasRadialMask K r)
    (hK : IsCompact K) (hc : Convex ℝ K) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2)
    (hl : 1/2 < l) (hs : ∀ t, l ≤ κ*r t^2) (hD : 0 ≤ D)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ D*exp (-l*k))
    (ha : exp (-(critical-(1-l)/2)) < ‖radialMomentCurve (fun t => κ*r t^2) a‖) :
    let s := fun t => κ*r t^2
    let v := radialMomentCurve s
    ∃ S A : ℂ → ℂ,
      (∀ᶠ z in 𝓝 (v a), z ∈ angularInterior s →
        AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0) ∧
      (∀ᶠ θ in 𝓝 a, ContinuousAt S (v θ) ∧ ContinuousAt A (v θ) ∧
        S (v θ) = ↑(s θ) ∧ A (v θ) = ↑θ ∧ deriv v θ ≠ 0 ∧
        Tendsto (deriv S) (𝓝[angularInterior s] (v θ)) (𝓝 (↑(deriv s θ) / deriv v θ)) ∧
        Tendsto (deriv A) (𝓝[angularInterior s] (v θ)) (𝓝 (deriv v θ)⁻¹)) := by
  let s := fun t => κ*r t^2
  let v := radialMomentCurve s
  let δ := exp (-(critical-(1-l)/2))
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hl0 := lt_trans (by norm_num : (0:ℝ) < 1/2) hl
  have hs0 (t) : 0 < s t := hl0.trans_le (hs t)
  have hS (θ) (hθ : δ < ‖v θ‖) : ContDiffAt ℝ 1 s θ :=
    (hr.convex_contDiffAt hK hc hκ hρ hl0 hs hD hE hθ).1
  obtain ⟨J,hJ,_,htrace⟩ := hr.convex_jump_deriv hK hc hκ hρ hl hs hD hE
  let S := angularInverse ρ ∘ J
  let A := angularLift S a
  have hprofile (θ) (hθ : δ < ‖v θ‖) :=
    angular_profile_derivatives (hS θ hθ) (hs0 θ) ρ
  have hcv : ContinuousAt v a := (hprofile a ha).2.2.2.1.continuousAt
  have hg : Continuous g := by unfold g; fun_prop
  have hslit : g (v a) ∈ Complex.slitPlane := by
    unfold g v
    rw [angular_rotated_contour (hs0 a),sub_self,zero_mul,add_zero,← Complex.ofReal_exp]
    exact Or.inl (exp_pos _)
  have hgs : ∀ᶠ θ in 𝓝 a, g (v θ) ∈ Complex.slitPlane :=
    (hg.continuousAt.comp hcv).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hchart (θ) (hθ : δ < ‖v θ‖) (ht : θ ∈ Ioo (a-π) (a+π))
      (hw : g (v θ) ∈ Complex.slitPlane) :
      (∀ᶠ z in 𝓝 (v θ), z ∈ angularInterior s →
        AnalyticAt ℂ S z ∧ AnalyticAt ℂ A z ∧ deriv A z ≠ 0) ∧
      ContinuousAt S (v θ) ∧ ContinuousAt A (v θ) ∧
        S (v θ) = ↑(s θ) ∧ A (v θ) = ↑θ ∧ deriv v θ ≠ 0 ∧
        Tendsto (deriv S) (𝓝[angularInterior s] (v θ)) (𝓝 (↑(deriv s θ) / deriv v θ)) ∧
        Tendsto (deriv A) (𝓝[angularInterior s] (v θ)) (𝓝 (deriv v θ)⁻¹) := by
    obtain ⟨hcJ,hJe,hJd⟩ := htrace θ hθ
    obtain ⟨hcS,hSe,hSa,hSd⟩ := angularInverse_deriv_limit hJ hθ hcJ hJe hJd
    obtain ⟨hdv,hne⟩ := (hprofile θ hθ).2.2.2
    obtain ⟨hcA,hAe,hAa,hAd⟩ := angularLift_deriv_limit hs0
      ((hS θ hθ).differentiableAt one_ne_zero) hdv hne ht hw hcS hSe hSa hSd
    refine ⟨?_,hcS,hcA,hSe,hAe,hne,hSd,hAd⟩
    have hn := eventually_nhdsWithin_iff.mp (hAd.eventually_ne (inv_ne_zero hne))
    filter_upwards [hSa,hAa,hn] with z hz hz' hz'' hi
    exact ⟨hz hi,hz' hi,hz'' hi⟩
  have ha' : a ∈ Ioo (a-π) (a+π) := ⟨sub_lt_self a pi_pos,lt_add_of_pos_right a pi_pos⟩
  refine ⟨S,A,(hchart a ha ha' hslit).1,?_⟩
  filter_upwards [hcv.norm.tendsto.eventually (lt_mem_nhds ha),
    Ioo_mem_nhds ha'.1 ha'.2,hgs] with θ hθ ht hw
  exact (hchart θ hθ ht hw).2

#print axioms HasRadialMask.convex_derivative_coordinates
end Wigner.Oval
end
