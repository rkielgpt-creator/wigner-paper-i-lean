module
public import OvalAngularJump

@[expose] public section

/-! Explicit inversion of the density and local recovery of the original
angle as boundary values of functions holomorphic on the interior side. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

/-- Inverse of fρ on the real line, using the principal logarithm. -/
def angularInverse (ρ : ℝ) (z : ℂ) : ℂ :=
  if ρ = 0 then z + 1 else Complex.log (↑(exp (-ρ)) - ρ*z) / (-ρ : ℂ)

private theorem angular_log_analytic {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z :=
  (show DifferentiableOn ℂ Complex.log Complex.slitPlane from
    fun _ h => (Complex.differentiableAt_log h).differentiableWithinAt).analyticOnNhd
      Complex.isOpen_slitPlane _ hz

private theorem angular_density_exp (ρ : ℝ) (s : ℝ → ℝ) (θ : ℝ) :
    ↑(exp (-ρ)) - (ρ : ℂ)*angularDensity ρ s θ = (↑(exp (-ρ*s θ)) : ℂ) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1) (b := s θ) (f := fun x : ℝ => exp (-ρ*x))
    (f' := fun x => -ρ * exp (-ρ*x))
    (fun x _ => by simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-ρ)).exp)
    ((show Continuous (fun x : ℝ => -ρ * exp (-ρ*x)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, mul_one] at he
  unfold angularDensity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (by linarith)

theorem angularInverse_density (ρ : ℝ) (s : ℝ → ℝ) (θ : ℝ) :
    angularInverse ρ (angularDensity ρ s θ) = ↑(s θ) := by
  unfold angularInverse
  split_ifs with h
  · subst ρ
    simp [angularDensity, intervalIntegral.integral_const]
  · have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast h
    rw [angular_density_exp, ← Complex.ofReal_log (exp_pos _).le, Real.log_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
    field_simp

theorem angularInverse_analytic (ρ : ℝ) (s : ℝ → ℝ) (θ : ℝ) :
    AnalyticAt ℂ (angularInverse ρ) (angularDensity ρ s θ) := by
  unfold angularInverse
  by_cases h : ρ = 0
  · simp only [ite_eq_left h]
    exact analyticAt_id.fun_add analyticAt_const
  · let g := fun z : ℂ => ↑(exp (-ρ)) - ρ*z
    have hg : AnalyticAt ℂ g (angularDensity ρ s θ) :=
      analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
    have hi : g (angularDensity ρ s θ) ∈ Complex.slitPlane := by
      unfold g
      rw [angular_density_exp,Complex.mem_slitPlane_iff,Complex.ofReal_re]
      exact Or.inl (exp_pos _)
    simp only [ite_eq_right h]
    exact ((angular_log_analytic hi).comp hg).div_const

/-- Subtract the real logarithmic radius from a local logarithm of the contour. -/
def angularLift (S : ℂ → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  a + (Complex.log (w * Complex.exp (-(a*Complex.I))) -
    (Complex.log (S w) / 2 + (1-S w))) / Complex.I

private theorem angularLift_eval {s : ℝ → ℝ} {S : ℂ → ℂ} {a θ : ℝ}
    (hs : 0 < s θ) (hS : S (radialMomentCurve s θ) = ↑(s θ))
    (hθ : θ ∈ Ioo (a-π) (a+π)) : angularLift S a (radialMomentCurve s θ) = ↑θ := by
  let b := log (s θ) / 2 + (1 - s θ)
  have he : radialMomentCurve s θ * Complex.exp (-(a*Complex.I)) =
      Complex.exp ((↑b : ℂ) + (θ-a)*Complex.I) := by
    have hb : exp b = √(s θ)*exp (1-s θ) := by
      unfold b
      rw [exp_add,exp_half, exp_log hs]
    rw [radialMomentCurve, ← hb, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hi : ((↑b : ℂ) + (θ-a)*Complex.I).im = θ - a := by simp
  unfold angularLift
  rw [hS,he,Complex.log_exp (by rw [hi]; linarith [hθ.1]) (by rw [hi]; linarith [hθ.2]),
    ← Complex.ofReal_log hs.le]
  unfold b
  push_cast
  field_simp
  ring

#print axioms angularInverse_density
#print axioms angularInverse_analytic

private theorem angularLift_continuous {S : ℂ → ℂ} {a : ℝ} {w : ℂ}
    (hS : ContinuousAt S w) (hs : S w ∈ Complex.slitPlane)
    (hw : w * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane) :
    ContinuousAt (angularLift S a) w := by
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hg : ContinuousAt g w := continuousAt_id.fun_mul continuousAt_const
  exact continuousAt_const.fun_add (((hg.clog hw).fun_sub
    (((hS.clog hs).div_const 2).fun_add (continuousAt_const.fun_sub hS))).div_const _)

private theorem angularLift_analytic {S : ℂ → ℂ} {a : ℝ} {w : ℂ}
    (hS : AnalyticAt ℂ S w) (hs : S w ∈ Complex.slitPlane)
    (hw : w * Complex.exp (-(a*Complex.I)) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (angularLift S a) w := by
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hg : AnalyticAt ℂ g w := analyticAt_id.fun_mul analyticAt_const
  have hl : AnalyticAt ℂ (fun z => Complex.log (g z)) w :=
    (angular_log_analytic hw).comp (f := g) hg
  have hm : AnalyticAt ℂ (fun z => Complex.log (S z)) w := (angular_log_analytic hs).comp hS
  exact analyticAt_const.fun_add ((hl.fun_sub
    (hm.div_const.fun_add (analyticAt_const.fun_sub hS))).div_const)

/-- Both the radial data and a real angular lift are traces of functions
holomorphic on the interior side near the chosen point. -/
theorem angular_side_coordinates {s : ℝ → ℝ} (hs : ∀ t, 0 < s t) (hc : Continuous s)
    {a ρ δ : ℝ} (ha : δ < ‖radialMomentCurve s a‖)
    {J : ℂ → ℂ} (hJ : AnalyticOnNhd ℂ J (angularInterior s ∩ {w | δ < ‖w‖}))
    (hb : ∀ θ, δ < ‖radialMomentCurve s θ‖ →
      ContinuousAt J (radialMomentCurve s θ) ∧
      J (radialMomentCurve s θ) = angularDensity ρ s θ) :
    ∃ S A : ℂ → ℂ,
      (∀ᶠ w in 𝓝 (radialMomentCurve s a), w ∈ angularInterior s →
        AnalyticAt ℂ S w ∧ AnalyticAt ℂ A w) ∧
      (∀ᶠ θ in 𝓝 a, ContinuousAt S (radialMomentCurve s θ) ∧
        ContinuousAt A (radialMomentCurve s θ) ∧
        S (radialMomentCurve s θ) = ↑(s θ) ∧ A (radialMomentCurve s θ) = ↑θ) := by
  let v := radialMomentCurve s
  let S := angularInverse ρ ∘ J
  let g := fun z : ℂ => z * Complex.exp (-(a*Complex.I))
  have hvc : Continuous v := by unfold v radialMomentCurve; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hi (θ) (hθ : δ < ‖v θ‖) : AnalyticAt ℂ (angularInverse ρ) (J (v θ)) := by
    rw [(hb θ hθ).2]
    exact angularInverse_analytic ρ s θ
  have he (θ) (hθ : δ < ‖v θ‖) : S (v θ) = ↑(s θ) := by
    rw [show S (v θ) = angularInverse ρ (J (v θ)) by rfl, (hb θ hθ).2, angularInverse_density]
  have hcS (θ) (hθ : δ < ‖v θ‖) : ContinuousAt S (v θ) :=
    (hi θ hθ).continuousAt.comp (hb θ hθ).1
  have hgs : g (v a) ∈ Complex.slitPlane := by
    have he' : g (v a) = (↑(√(s a) * exp (1-s a)) : ℂ) := by
      unfold g v radialMomentCurve
      rw [Complex.exp_neg, mul_comm (Complex.exp _), mul_assoc,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
    rw [he',Complex.mem_slitPlane_iff,Complex.ofReal_re]
    exact Or.inl (mul_pos (Real.sqrt_pos.mpr (hs _)) (exp_pos _))
  have hss (θ) (hθ : δ < ‖v θ‖) : S (v θ) ∈ Complex.slitPlane := by
    rw [he θ hθ,Complex.mem_slitPlane_iff,Complex.ofReal_re]
    exact Or.inl (hs _)
  have hgn : ∀ᶠ w in 𝓝 (v a), g w ∈ Complex.slitPlane :=
    hg.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hgs)
  have hsn : ∀ᶠ w in 𝓝 (v a), S w ∈ Complex.slitPlane :=
    (hcS a ha).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (hss a ha))
  refine ⟨S,angularLift S a,?_,?_⟩
  · filter_upwards [hgn,hsn,(hb a ha).1.tendsto.eventually (hi a ha).eventually_analyticAt,
      continuous_norm.continuousAt.tendsto.eventually (lt_mem_nhds ha)] with w hw hw' hi' hr hI
    have hS : AnalyticAt ℂ S w := hi'.comp (hJ _ ⟨hI,hr⟩)
    exact ⟨hS,angularLift_analytic hS hw' hw⟩
  · filter_upwards [hvc.continuousAt.tendsto.eventually hgn,
      hvc.norm.continuousAt.tendsto.eventually (lt_mem_nhds ha),
      Ioo_mem_nhds (sub_lt_self a pi_pos) (lt_add_of_pos_right a pi_pos)] with θ hgθ hθ hθ'
    exact ⟨hcS θ hθ,angularLift_continuous (hcS θ hθ) (hss θ hθ) hgθ,
      he θ hθ,angularLift_eval (hs θ) (he θ hθ) hθ'⟩

#print axioms angular_side_coordinates

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l C : ℝ} {L : ℝ≥0}

/-- The local recovery delivered by the common estimate at a normalized
point. Analyticity is asserted on the interior side, with continuous
boundary values in the prescribed original angular parametrization. -/
theorem HasRadialMask.angular_coordinates (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 1/2 < l)
    (hs : ∀ t, l ≤ κ * r t^2) (hC : 0 ≤ C)
    (hE : ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k))
    (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t)
    {a : ℝ} (ha : κ*r a^2 = 1) :
    let s := fun t => κ*r t^2
    ∃ S A : ℂ → ℂ,
      (∀ᶠ w in 𝓝 (radialMomentCurve s a), w ∈ angularInterior s →
        AnalyticAt ℂ S w ∧ AnalyticAt ℂ A w) ∧
      (∀ᶠ θ in 𝓝 a, ContinuousAt S (radialMomentCurve s θ) ∧
        ContinuousAt A (radialMomentCurve s θ) ∧
        S (radialMomentCurve s θ) = ↑(s θ) ∧ A (radialMomentCurve s θ) = ↑θ) := by
  obtain ⟨J,hJ,_,hb⟩ := hr.angular_jump hK hc hκ hρ hl hs hC hE hL hd
  refine angular_side_coordinates (s := fun t => κ*r t^2)
    (fun t => (lt_trans (by norm_num : (0:ℝ) < 1/2) hl).trans_le (hs t))
    hL.continuous ?_ hJ hb
  simp only [radialMomentCurve,ha,sqrt_one,sub_self,exp_zero,Complex.ofReal_one,
    mul_one,Complex.norm_exp_ofReal_mul_I]
  apply Real.exp_lt_one_iff.mpr
  unfold critical
  have h := Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
  norm_num at h
  linarith

#print axioms HasRadialMask.angular_coordinates
end Wigner.Oval
end
