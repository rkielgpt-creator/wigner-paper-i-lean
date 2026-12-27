module
public import OvalNearDiskGauge

@[expose] public section

/-! The near-disk converse with a fixed spectral starting index.
This joins the physical upper spectral excess to a holomorphic extension
of the actual reciprocal gauge, with quantitative derivative bounds. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology Real MeasureTheory Metric Wigner.Fock
open scoped NNReal Pointwise

variable {K : Set ℂ} {r : ℂ → ℝ} {J : ℂ → ℂ} {b C δ L R : ℝ} {N : ℕ}

private theorem unit_angle {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t : ℝ, Complex.exp (t * Complex.I) = u := by
  change u ∈ Set.range (fun t : ℝ => Complex.exp (t * Complex.I))
  rw [Complex.range_exp_mul_I,Metric.mem_sphere,dist_zero_right]
  exact hu

theorem profile_curve (hr : ∀ u, ‖u‖ = 1 → 1 ≤ r u) (t : ℝ) :
    radialMomentCurve (fun x => profile r x ^ 2) t =
      momentRadius r (Complex.exp (t * Complex.I)) • Complex.exp (t * Complex.I) := by
  have h : 0 ≤ profile r t :=
    zero_le_one.trans (hr _ (Complex.norm_exp_ofReal_mul_I _))
  rw [radialMomentCurve,Real.sqrt_sq h, Complex.real_smul, mul_comm]
  rfl

/-- Relate the radial-shell and angular-moment descriptions of the same
interior region. -/
theorem profile_interior (hr : ∀ u, ‖u‖ = 1 → 1 ≤ r u)
    {w : ℂ} (hw : 0 < ‖w‖)
    (hq : ‖w‖ < momentRadius r (NormedSpace.normalize w)) :
    w ∈ angularInterior (fun t => profile r t ^ 2) := by
  have hu := NormedSpace.norm_normalize (norm_pos_iff.mp hw)
  obtain ⟨t,ht⟩ := unit_angle hu
  refine ⟨t,‖w‖,hw.le,?_,?_⟩
  · rw [profile_curve hr,ht,norm_smul,Real.norm_eq_abs,hu,mul_one,
      abs_of_pos (hw.trans hq)]
    exact hq
  · rw [circleMap_zero,ht,← Complex.real_smul,NormedSpace.norm_smul_normalize]

/-- Transfer the holomorphic jump and its pointwise boundary continuity
to the whole closed radial shell. -/
theorem profile_jump (hc : ContinuousOn r {u | ‖u‖ = 1})
    (hr : ∀ u, ‖u‖ = 1 → 1 ≤ r u)
    (hR : exp (-critical) < R)
    (ha : AnalyticOnNhd ℂ J (angularInterior (fun t => profile r t ^ 2) ∩
      {w | exp (-critical) < ‖w‖}))
    (ht : ∀ θ, ContinuousAt J (radialMomentCurve (fun t => profile r t ^ 2) θ) ∧
      J (radialMomentCurve (fun t => profile r t ^ 2) θ) = (profile r θ : ℂ)^2 - 1) :
    DiffContOnCl ℂ J (shell (momentRadius r) R) ∧
      ∀ u, ‖u‖ = 1 → J (momentRadius r u • u) = (r u : ℂ)^2 - 1 := by
  have hb (u : ℂ) (hu : ‖u‖ = 1) :
      ContinuousAt J (momentRadius r u • u) ∧ J (momentRadius r u • u) = (r u : ℂ)^2 - 1 := by
    obtain ⟨θ,rfl⟩ := unit_angle hu
    have h := ht θ
    rw [profile_curve hr] at h
    exact h
  have hpos := (exp_pos _).trans hR
  refine ⟨⟨?_,?_⟩,fun u hu => (hb u hu).2⟩
  · intro w hw
    exact (ha w ⟨profile_interior hr (hpos.trans hw.1) hw.2,hR.trans hw.1⟩).differentiableAt.differentiableWithinAt
  · intro w hw
    obtain ⟨hw₀,hi | ⟨u,hu,rfl⟩⟩ := shell_cases hpos (momentRadius_continuous hc) hw
    · exact (ha w ⟨profile_interior hr (hpos.trans_le hw₀) hi,
        hR.trans_le hw₀⟩).continuousAt.continuousWithinAt
    · exact (hb u hu).1.continuousWithinAt

/-- Quantitative near-disk upper estimate at unit Planck scale.
The operator hypothesis is imposed at the squared dilations k ≥ N.
All bounds on the contour and on the holomorphic jump are conclusions
of the physical moment estimates and the disk inclusions. -/
theorem near_disk_strip_of_excess (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : ball 0 1 ⊆ K) (ho : K ⊆ closedBall 0 (1+δ))
    (hC : 0 ≤ C)
    (hE : ∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ)))
    (hb : 0 < b) (hbc : b < critical) (hδ : 0 < δ)
    (hL : L = log (1/δ)) (hL' : 1 ≤ L)
    (hwide : 2/(critical-b) ≤ L) (hN : critical * N ≤ L)
    (hsep : log (6/(1-exp (-b))) ≤ L)
    (hsize : 2/(1-b/critical) *
      log (64*stripConstant b C/(exp (-b)*(1-b/critical))) ≤ L) :
    StripEstimate (diskRadius K) b L (stripConstant b C * δ ^ (1-b/critical)) := by
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have h := (Real.log_le_iff_le_exp (by positivity)).mp hsep
  rw [hL,Real.exp_log (by positivity),div_le_div_iff₀ h₁ hδ] at h
  have hsep' : 3*δ ≤ (1-exp (-b))/2 := by linarith
  have hδ' : δ ≤ 1/4 := by linarith [exp_pos (-b)]
  have hα := sub_pos.mpr ((div_lt_one (hb.trans hbc)).mpr hbc)
  have hα' := sub_le_self (1:ℝ) (div_nonneg hb.le (hb.trans hbc).le)
  have hrc := diskRadius_continuous hδ hc hi ho
  have hr (u : ℂ) (hu : ‖u‖ = 1) := diskRadius_bounds hδ hi ho hu
  have hp : Continuous (profile (diskRadius K)) := by
    apply continuousOn_univ.mp
    exact hrc.comp (show Continuous (fun t : ℝ => Complex.exp (t * Complex.I)) by
      fun_prop).continuousOn fun t _ => Complex.norm_exp_ofReal_mul_I t
  have hR (t) : profile (diskRadius K) t ^ 2 ∈ Icc 1 (1+3*δ) := by
    obtain ⟨hl,hu⟩ := hr _ (Complex.norm_exp_ofReal_mul_I t)
    unfold profile
    exact ⟨by nlinarith, by nlinarith⟩
  have hs := diskRadius_lipschitz hδ hδ' hc hi ho
  obtain ⟨J,ha,ht,hbnd⟩ := angularJump_near_disk hK (diskRadius_mask hδ hK hc hi ho)
    hp (near_disk_area hδ' ho) hs (profile_derivatives hs) hR hC hE hb hbc hδ hL hL'
    hwide hN hsep'
  obtain ⟨hJ,ht'⟩ := profile_jump hrc (fun u hu => (hr u hu).1)
    (inner_radius_bounds hbc hL' hwide).1 ha ht
  exact near_disk_power_strip hb hδ hα hα' (stripConstant_ge hb hbc C)
    hL hL' hsep hsize hrc hr hJ ht' hbnd

#print axioms profile_curve
#print axioms profile_interior
#print axioms profile_jump
#print axioms near_disk_strip_of_excess

end Wigner.Oval.BoundaryQuotient
