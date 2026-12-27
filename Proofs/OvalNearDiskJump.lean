module
public import OvalNearDiskMoment
public import OvalNearDiskSeries

@[expose] public section

/-! The physical moment and jump theorems at unit scale and zero offset
give quantitative control on the inner circle. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Real Set Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise NNReal

variable {b C δ L : ℝ} {N : ℕ} {K : Set ℂ} {r : ℝ → ℝ}

/-- Uniform bound for the constant in the physical moment estimate. -/
def momentBound (C : ℝ) : ℝ :=
  √((exp (1/2) + C) * (1 + C + 5/4) * exp 4)

/-- Explicit upper bound for the coefficient in the fixed-width estimate. -/
def stripConstant (b C : ℝ) : ℝ :=
  30 / (1 - exp (-b)) + exp (1/critical) *
    (3 / (1 - exp (-b)) + momentBound C / (1 - exp (-(critical-b)/2)))

theorem stripConstant_ge (hb : 0 < b) (hbc : b < critical) (C : ℝ) :
    3 ≤ stripConstant b C := by
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (show -(critical-b)/2 < 0 by linarith))
  unfold stripConstant momentBound
  exact le_add_of_le_of_nonneg ((le_div_iff₀ h₁).mpr (by linarith [exp_pos (-b)])) (by positivity)

theorem inner_radius_bounds (hbc : b < critical) (hL : 1 ≤ L)
    (hwide : 2/(critical-b) ≤ L) :
    exp (-critical) < exp (-b - 1/L) ∧ exp (-b - 1/L) ≤ exp (-b) := by
  have hL' : 0 < L := by linarith
  rw [div_le_iff₀ (sub_pos.mpr hbc)] at hwide
  have h : 1/L ≤ (critical-b)/2 := (div_le_iff₀ hL').mpr (by linarith)
  rw [exp_lt_exp,exp_le_exp]
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

/-- Uniform control of the actual Laurent series, using physical excess
only starting at the specified natural index. -/
theorem angularLaurent_near_disk
    (hK : IsCompact K) (hr : HasRadialMask K r) (hc : Continuous r)
    (hvol : √(volume.real K / π) ≤ 5/4)
    (hs : LipschitzWith 4 (fun t => r t ^ 2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => r u ^ 2) t)
    (hR : ∀ t, r t ^ 2 ∈ Icc 1 (1+3*δ))
    (hC : 0 ≤ C)
    (hE : ∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ)))
    (hb : 0 < b) (hbc : b < critical) (hδ : 0 < δ)
    (hL : L = log (1/δ)) (hL' : 1 ≤ L)
    (hwide : 2/(critical-b) ≤ L) (hN : critical * N ≤ L)
    {w : ℂ} (hw : ‖w‖ = exp (-b - 1/L)) :
    ‖angularLaurent 0 (fun t => r t ^ 2) w‖ ≤ exp (1/critical) *
      (3 / (1-exp (-b)) + momentBound C / (1-exp (-(critical-b)/2))) * δ ^ (1-b/critical) := by
  have hu (k : ℕ) (hk : N ≤ k) :
      localizationExcess (h := 1) zero_lt_one (hK.smul (√(1*((k:ℝ)+0)))) ≤
        C * exp (-1*(k:ℝ)) := by simpa using hE k hk
  have hE' := (eventually_ge_atTop N).mono hu
  have hl (t) : 1 ≤ 1 * r t ^ 2 := by simpa using (hR t).1
  have hs' : LipschitzWith 4 (fun t => 1 * r t ^ 2) := by simpa
  have hd' : ∀ᵐ t, DifferentiableAt ℝ (fun u => 1 * r u ^ 2) t := by simpa
  have hw' : exp (-(critical - (1-1)/2)) < ‖w‖ := by
    simpa [hw] using (inner_radius_bounds hbc hL' hwide).1
  have hsum := (hr.angular_laurent hK hc zero_lt_one (ρ := 0) (by norm_num)
    zero_le_one hl hC hE' hs' hd' hw').2
  simp only [one_mul] at hsum
  refine near_disk_laurent hb hbc hδ (show 0 ≤ momentBound C from sqrt_nonneg _)
    hL hL' hwide hN
    (angularMoment_near_disk hs (hr.periodic.comp fun x => x^2) hd hR) ?_ hw hsum
  intro k hk hn
  have h := hr.angular_moment_decay hK hc zero_lt_one (ρ := 0) (by norm_num)
    zero_le_one hl hn hC (hu k hk) hs' hd'
  simp only [one_mul,sub_self,zero_div,sub_zero] at h
  apply h.trans
  unfold momentBound
  gcongr

/-- The jump and its inner-circle bound follow from the actual spectral
excess, unit-scale radial regularity and the explicit size hypotheses. -/
theorem angularJump_near_disk
    (hK : IsCompact K) (hr : HasRadialMask K r) (hc : Continuous r)
    (hvol : √(volume.real K / π) ≤ 5/4)
    (hs : LipschitzWith 4 (fun t => r t ^ 2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => r u ^ 2) t)
    (hR : ∀ t, r t ^ 2 ∈ Icc 1 (1+3*δ))
    (hC : 0 ≤ C)
    (hE : ∀ k : ℕ, N ≤ k → localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(k : ℝ))) ≤ C * exp (-(k : ℝ)))
    (hb : 0 < b) (hbc : b < critical) (hδ : 0 < δ)
    (hL : L = log (1/δ)) (hL' : 1 ≤ L)
    (hwide : 2/(critical-b) ≤ L) (hN : critical * N ≤ L)
    (hsep : 3*δ ≤ (1-exp (-b))/2) :
    let s := fun t => r t ^ 2
    ∃ J : ℂ → ℂ, AnalyticOnNhd ℂ J (angularInterior s ∩ {w | exp (-critical) < ‖w‖}) ∧
      (∀ θ, ContinuousAt J (radialMomentCurve s θ) ∧
        J (radialMomentCurve s θ) = (r θ : ℂ)^2 - 1) ∧
      ∀ w, ‖w‖ = exp (-b-1/L) → ‖J w‖ ≤ stripConstant b C * δ ^ (1-b/critical) := by
  let s := fun t => r t ^ 2
  have hE' : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(1*((k:ℝ)+0)))) ≤ C * exp (-1*(k:ℝ)) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa using hE k hk
  have hl (t) : 1 ≤ 1 * r t ^ 2 := by simpa using (hR t).1
  have hj := hr.angular_jump hK hc zero_lt_one (ρ := 0) (by norm_num)
    (by norm_num : (1:ℝ)/2 < 1) hl hC hE' (L := 4) (by simpa) (by simpa)
  simp only [one_mul,sub_self,zero_div,sub_zero] at hj
  obtain ⟨J,ha,he,ht⟩ := hj
  have hrd (θ) : exp (-b) < ‖radialMomentCurve s θ‖ := by
    have hm := (radialMomentCurve_size (s := s) (hR θ).1).1
    have hθ : s θ ≤ 1 + 3*δ := (hR θ).2
    linarith [exp_lt_one_iff.mpr (neg_neg_of_pos hb)]
  refine ⟨J,ha,?_,?_⟩
  · intro θ
    have h := ht θ ((exp_lt_exp.mpr (neg_lt_neg hbc)).trans (hrd θ))
    rw [angularDensity_zero,Complex.ofReal_pow] at h
    exact h
  · intro w hw
    have hw' : ‖w‖ ≤ exp (-b) := hw.le.trans (inner_radius_bounds hbc hL' hwide).2
    have hi : w ∈ angularInterior s :=
      ⟨w.arg,‖w‖,norm_nonneg _,hw'.trans_lt (hrd w.arg),circleMap_zero_norm_arg _⟩
    rw [he hi, Pi.sub_apply, stripConstant, add_mul]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ (angularLaurent_near_disk hK hr hc hvol hs hd hR hC hE
      hb hbc hδ hL hL' hwide hN hw)
    apply (angularCauchy_near_disk hs hd hR hb hsep hw').trans
    have hδ' : δ ≤ 1 := by linarith [exp_pos (-b)]
    have hpow : δ ≤ δ ^ (1-b/critical) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ'
        (show 1-b/critical ≤ 1 from sub_le_self _ (div_nonneg hb.le (hb.trans hbc).le))
    have hpos := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
    rw [mul_comm 30 δ,mul_div_assoc,mul_comm δ]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

#print axioms angularLaurent_near_disk
#print axioms angularJump_near_disk

end Wigner.Oval.BoundaryQuotient
