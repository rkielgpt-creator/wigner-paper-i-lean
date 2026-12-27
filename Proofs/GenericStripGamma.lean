module
public import GenericStripOscillation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# A sign-preserving incomplete gamma estimate for bp:generic

Account 5. Work directly inside the interval between the two perturbed
squared radii. Its part above the unperturbed radius gives a lower bound
without controlling a Taylor remainder.
-/

noncomputable section
namespace Wigner.Strip.Generic
open Real Set MeasureTheory

/-- The unnormalized radial density used for the vacuum cross entry. -/
def gammaDensity (k : ℕ) (x : ℝ) := exp (-x) * x ^ ((k : ℝ) / 2)

/-- The actual incomplete gamma tail in the vacuum cross entry. -/
def gammaTail (k : ℕ) (x : ℝ) := ∫ u in Ioi x, gammaDensity k u

theorem gammaDensity_continuous (k : ℕ) : Continuous (gammaDensity k) :=
  continuous_id.neg.rexp.mul (Real.continuous_rpow_const (by positivity))

theorem gammaDensity_integrable (k : ℕ) : IntegrableOn (gammaDensity k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < (k : ℝ)/2 + 1 by positivity)
  rw [add_sub_cancel_right] at h
  exact h

theorem gammaTail_continuous_comp (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) : Continuous (fun t => gammaTail k (f t)) := by
  have he : (fun t => gammaTail k (f t)) =
      fun t => gammaTail k 0 - ∫ u in 0..f t, gammaDensity k u := by
    funext t
    unfold gammaTail
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (gammaDensity_integrable k) (hn t), sub_sub_cancel]
  rw [he]
  exact continuous_const.sub
    ((intervalIntegral.continuous_primitive
      (μ := volume) (gammaDensity_continuous k).intervalIntegrable 0).comp hf)

/-- Keep the interval [S,S+ℓ] alone, where the exponential loses at most
exp(-δ) and each power is at least the one at k. -/
theorem gammaTail_sub_lower (k : ℕ) {a b S ℓ δ : ℝ}
    (ha : 0 ≤ a) (haS : a ≤ S) (hS : (k : ℝ) ≤ S)
    (hℓ : 0 ≤ ℓ) (hδ : ℓ ≤ δ) (hb : S + ℓ ≤ b) :
    ℓ * (exp (-δ) * gammaDensity k k * exp (-(S - k))) ≤
      gammaTail k a - gammaTail k b := by
  have hc := gammaDensity_continuous k
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] gammaDensity k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (exp_pos _).le (Real.rpow_nonneg (ha.trans ht.1.le) _)
  have hsub : S ≤ S + ℓ := le_add_of_nonneg_right hℓ
  unfold gammaTail
  rw [intervalIntegral.integral_Ioi_sub_Ioi
    ((gammaDensity_integrable k).mono_set (Ioi_subset_Ioi ha)) (haS.trans (hsub.trans hb))]
  calc
    _ = ∫ _t in S..S+ℓ, exp (-(S+δ)) * (k : ℝ) ^ ((k : ℝ)/2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, gammaDensity]
      rw [show -(S+δ) = -δ + -(k:ℝ) + -(S-k) by ring, exp_add, exp_add]
      ring
    _ ≤ ∫ t in S..S+ℓ, gammaDensity k t := by
      refine intervalIntegral.integral_mono_on hsub intervalIntegrable_const
        (hc.intervalIntegrable _ _) ?_
      intro t ht
      exact mul_le_mul (exp_le_exp.mpr (by linarith [ht.2]))
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hS.trans ht.1) (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (exp_pos _).le
    _ ≤ _ := intervalIntegral.integral_mono_interval haS hsub hb hnn (hc.intervalIntegrable _ _)

private theorem gammaTail_forward (k : ℕ) {m r η T q : ℝ}
    (hm : 0 < m) (hr : m ≤ r) (hT : 0 ≤ T) (hS : (k : ℝ) ≤ T * r^2)
    (hη : 0 ≤ η) (hηm : η ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (2*T*m*η*q) * (exp (-(2*T*m*η)) * gammaDensity k k * exp (-(T*r^2 - k))) ≤
      gammaTail k (T * (r-η*q)^2) - gammaTail k (T * (r+η*q)^2) := by
  have hd : η*q ≤ m := (mul_le_of_le_one_right hη hq').trans hηm
  refine gammaTail_sub_lower k (by positivity) ?_ hS (by positivity)
    (mul_le_of_le_one_right (by positivity) hq') ?_
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr (hd.trans hr))
        (sub_le_self _ (mul_nonneg hη hq)) 2) hT
  · have hmain := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2*T*η*q by positivity)
    have hrem := mul_nonneg hT (sq_nonneg (η*q))
    linarith only [hmain, hrem]

/-- Pointwise signed difference, including the zero phase and both signs
of the cosine. -/
theorem gammaTail_signed (k : ℕ) {m r η T q : ℝ}
    (hm : 0 < m) (hr : m ≤ r) (hT : 0 ≤ T) (hS : (k : ℝ) ≤ T * r^2)
    (hη : 0 ≤ η) (hηm : η ≤ m) (hq : |q| ≤ 1) :
    (2*T*m*η * exp (-(2*T*m*η)) * gammaDensity k k) * (exp (-(T*r^2 - k)) * q^2) ≤
      q * (gammaTail k (T * (r-η*q)^2) - gammaTail k (T * (r+η*q)^2)) := by
  rcases le_total 0 q with h | h
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (gammaTail_forward k hm hr hT hS hη hηm h (le_trans (le_abs_self _) hq)) h)
    exact le_of_eq (by ring)
  · have h' := neg_nonneg.mpr h
    have hb := mul_le_mul_of_nonneg_left
      (gammaTail_forward k hm hr hT hS hη hηm h' (le_trans (neg_le_abs _) hq)) h'
    rw [mul_neg η q, sub_neg_eq_add, ← sub_eq_add_neg] at hb
    apply le_trans _ (le_trans hb _)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

/-- Real part of the unnormalized angular Fourier integral appearing
in the vacuum-to-k matrix entry for the perturbation with amplitude η. -/
def angularGamma (k : ℕ) (r : ℝ → ℝ) (T η : ℝ) : ℝ :=
  angularMean (fun t => cos (k*t) * gammaTail k (T * (r t + η * cos (k*t))^2))

/-- Direct lower bound for the difference of the signed real angular
integrals, using the same normalized average as bp:oscillatory. -/
theorem angularGamma_lower (k : ℕ) {r : ℝ → ℝ} {m η : ℝ}
    (hc : Continuous r) (hm : 0 < m) (hr : ∀ t, m ≤ r t)
    (hη : 0 ≤ η) (hηm : η ≤ m) :
    let T := (k : ℝ) / m^2
    let δ := 2*T*m*η
    let f := fun t => exp (-(k : ℝ) * (r t ^ 2 / m ^ 2 - 1))
    (δ * exp (-δ) * gammaDensity k k) * angularMean (fun t => f t * cos (k*t)^2) ≤
      angularGamma k r T (-η) - angularGamma k r T η := by
  intro T δ f
  have hT : 0 ≤ T := by unfold T; positivity
  have hS (t : ℝ) : (k : ℝ) ≤ T * r t^2 := calc
    _ = T * m^2 := by unfold T; rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (hr t) 2) hT
  have hfe (t : ℝ) : f t = exp (-(T * r t^2 - k)) := by
    unfold f T
    congr 1
    ring
  have hcont (z : ℝ) : Continuous (fun t => cos (k*t) *
      gammaTail k (T * (r t + z * cos (k*t))^2)) := by
    refine Continuous.mul (by fun_prop)
      (gammaTail_continuous_comp k (f := fun t => T * (r t + z * cos (k*t))^2)
        (by fun_prop) (fun t => by positivity))
  have hf : Continuous f := by unfold f; fun_prop
  unfold angularGamma angularMean
  rw [← mul_div_assoc, ← sub_div, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hcont (-η)).intervalIntegrable _ _)
      ((hcont η).intervalIntegrable _ _)]
  apply div_le_div_of_nonneg_right _ two_pi_pos.le
  apply intervalIntegral.integral_mono_on two_pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (((hcont (-η)).sub (hcont η)).intervalIntegrable _ _)
  intro t _
  rw [Pi.sub_apply, ← mul_sub, neg_mul η, ← sub_eq_add_neg, hfe]
  exact gammaTail_signed k hm (hr t) hT (hS t) hη hηm (abs_cos_le_one _)

/-- Selection of one perturbation by a lower bound for its real angular
integral, uniform over all positive frequencies and all 0 ≤ η ≤ m.
The physical matrix normalization is external to this angular estimate. -/
theorem generic_strip_gamma {s : ℝ} {F : ℂ → ℂ}
    (hs : 0 < s)
    (hper : ∀ z : ℂ, |z.im| < s → F (z + 2 * π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hreal : ∀ t : ℝ, (F t).im = 0)
    (hpos : ∀ t : ℝ, 0 < (F t).re) :
    let r := fun t : ℝ => (F t).re
    ∃ m : ℝ, 0 < m ∧ IsLeast (range r) m ∧
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 ≤ η → η ≤ m →
        let T := (k : ℝ) / m^2
        let δ := 2*T*m*η
        let f := fun t => exp (-(k : ℝ) * (r t ^ 2 / m ^ 2 - 1))
        c / √(k : ℝ) ≤ angularMean f ∧
        ∃ z : ℝ, (z = -η ∨ z = η) ∧
          (δ * exp (-δ) * gammaDensity k k) * (d * angularMean f) / 2 ≤
            |angularGamma k r T z| := by
  intro r
  obtain ⟨m, hm, hleast, c, d, hc, hd, hest⟩ :=
    generic_strip_estimates hs hper hf hreal hpos
  have hrc : Continuous r := by
    have ho : IsOpen {z : ℂ | |z.im| < s} := isOpen_lt Complex.continuous_im.abs continuous_const
    exact continuous_iff_continuousAt.mpr (fun t =>
      ((hf.differentiableAt (ho.mem_nhds (show (t:ℂ) ∈ {z : ℂ | |z.im| < s} by
        simpa using hs))).hasDerivAt.real_of_complex).continuousAt)
  have hr (t : ℝ) : m ≤ r t := hleast.2 (mem_range_self t)
  refine ⟨m, hm, hleast, c, d, hc, hd, ?_⟩
  intro k hk η hη hηm T δ f
  obtain ⟨_, hmass, hosc⟩ := hest k hk
  have hA : 0 ≤ δ * exp (-δ) * gammaDensity k k := by
    unfold δ T gammaDensity
    positivity
  have hb := (mul_le_mul_of_nonneg_left hosc hA).trans
    (angularGamma_lower k hrc hm hr hη hηm)
  change (δ * exp (-δ) * gammaDensity k k) * (d * angularMean f) ≤
    angularGamma k r T (-η) - angularGamma k r T η at hb
  refine ⟨hmass, ?_⟩
  rcases le_total (angularGamma k r T (-η)) (-angularGamma k r T η) with h | h
  · refine ⟨η, Or.inr rfl, ?_⟩
    exact le_trans (by linarith only [hb, h]) (neg_le_abs _)
  · refine ⟨-η, Or.inl rfl, ?_⟩
    exact le_trans (by linarith only [hb, h]) (le_abs_self _)

#print axioms gammaTail_sub_lower
#print axioms gammaTail_signed
#print axioms angularGamma_lower
#print axioms generic_strip_gamma

end Wigner.Strip.Generic
