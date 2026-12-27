module
public import PositiveStrip

@[expose] public section

/-!
# The fourth-harmonic example in the positive strip theorem

Account 5 for Ryan Kielhorn, adapting the first example in the bounded
planar team's strip.tex, Corollary bp:shear. An affine ellipse would have
constant inverse-image norm along its frontier. Evaluate at antipodal
pairs on the axes and the diagonals and apply the parallelogram identity.
-/
noncomputable section
namespace Wigner.Strip.Fourth
open Set Metric Real Wigner.Strip.Chord Wigner.Strip.Interior

/-- Holomorphic lift of the radial function 1 + δ cos(4θ). -/
def radius (δ : ℝ) (z : ℂ) : ℂ := 1 + δ * Complex.cos (4 * z)

theorem radius_real (δ t : ℝ) :
    radius δ t = ↑(1 + δ * cos (4*t) : ℝ) := by
  unfold radius
  push_cast
  rfl

private theorem periodic (δ : ℝ) : Function.Periodic (radius δ) (2 * π) := by
  intro z
  have hp := Complex.cos_periodic.nat_mul 4 (4 * z)
  norm_num only [Nat.cast_ofNat] at hp
  rw [radius, radius, mul_add, hp]

private theorem strip_bound {δ : ℝ} {z : ℂ} (hz : |z.im| < 1) :
    ‖radius δ z - 1‖ ≤ |δ| * exp 4 := by
  have hp : ‖Complex.exp ((4*z) * Complex.I)‖ ≤ exp 4 := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_I_re]
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    linarith [(abs_lt.mp hz).1]
  have hn : ‖Complex.exp (-(4*z) * Complex.I)‖ ≤ exp 4 := by
    rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    linarith [(abs_lt.mp hz).2]
  rw [radius, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp ((4*z) * Complex.I)) (Complex.exp (-(4*z) * Complex.I))]

private theorem antipode (δ t : ℝ) :
    polarPoint (radius δ) (t + π) = -polarPoint (radius δ) t := by
  have h : cos (4 * (t + π)) = cos (4*t) := by
    rw [show 4 * (t + π) = 4 * t + ↑(2:ℕ) * (2 * π) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  simp only [polarPoint, radius_real, Complex.ofReal_re, h]
  apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im] <;> ring

private theorem axes (δ : ℝ) :
    polarPoint (radius δ) 0 = (1 + δ) • (1 : ℂ) ∧
    polarPoint (radius δ) (π / 2) = (1 + δ) • Complex.I ∧
    polarPoint (radius δ) (π / 4) = ((1 - δ) * √2 / 2) • (1 + Complex.I) ∧
    polarPoint (radius δ) (-(π / 4)) = ((1 - δ) * √2 / 2) • (1 - Complex.I) := by
  have hx : 4 * (π / 2) = 2 * π := by ring
  have hy : 4 * (π / 4) = π := by ring
  have hz : 4 * (-(π / 4)) = -π := by ring
  simp only [polarPoint, radius_real, Complex.ofReal_re, hx, hy, hz]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    simp [circleMap_zero_re, circleMap_zero_im, Real.sin_pi_div_four,
      Real.cos_pi_div_four] <;> ring

private theorem norm_pair (H : ℂ ≃ᵃ[ℝ] ℂ) {x : ℂ}
    (h₁ : ‖H x‖ = 1) (h₂ : ‖H (-x)‖ = 1) :
    ‖H.linear x‖ ^ 2 = 1 - ‖H 0‖ ^ 2 := by
  have he (v : ℂ) : H v = H 0 + H.linear v := by
    simpa only [vadd_eq_add, add_zero, add_comm] using H.map_vadd 0 v
  rw [he] at h₁
  rw [he, map_neg, ← sub_eq_add_neg] at h₂
  have hp := parallelogram_law_with_norm ℝ (H 0) (H.linear x)
  rw [h₁, h₂] at hp
  linarith

/-- No nondegenerate affine ellipse can have the prescribed frontier. -/
theorem not_ellipse {δ : ℝ} (hδ : δ ≠ 0)
    (hf : range (polarPoint (radius δ)) = frontier (radialBody (radius δ)))
    (F : ℂ ≃ᵃ[ℝ] ℂ) :
    radialBody (radius δ) ≠ F '' closedBall (0 : ℂ) 1 := by
  intro he
  let G : ℂ ≃ₜ ℂ := ⟨F.toEquiv, F.toAffineMap.continuous_of_finiteDimensional,
    F.symm.toAffineMap.continuous_of_finiteDimensional⟩
  let H := F.symm
  have hunit (t : ℝ) : ‖H (polarPoint (radius δ) t)‖ = 1 := by
    have hmem : polarPoint (radius δ) t ∈ frontier (radialBody (radius δ)) :=
      hf ▸ mem_range_self t
    rw [he] at hmem
    change polarPoint (radius δ) t ∈ frontier (G '' closedBall (0 : ℂ) 1) at hmem
    rw [← G.image_frontier, frontier_closedBall _ one_ne_zero] at hmem
    obtain ⟨u, hu, h⟩ := hmem
    rw [← h]
    change ‖F.symm (F u)‖ = 1
    rw [F.symm_apply_apply]
    simpa using hu
  have hn (t : ℝ) : ‖H.linear (polarPoint (radius δ) t)‖ ^ 2 = 1 - ‖H 0‖ ^ 2 :=
    norm_pair H (hunit t) (by rw [← antipode]; exact hunit _)
  obtain ⟨hx, hy, hu, hv⟩ := axes δ
  have ha := congrArg₂ (· + ·) (hn 0) (hn (π/2))
  have hb := congrArg₂ (· + ·) (hn (π/4)) (hn (-(π/4)))
  rw [hx, hy, map_smul, map_smul, norm_smul, norm_smul] at ha
  rw [hu, hv, map_smul, map_smul, map_add, map_sub, norm_smul, norm_smul] at hb
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at ha hb
  rw [← mul_add, parallelogram_law_with_norm ℝ, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hb
  have hne : H.linear 1 ≠ 0 := by
    rw [← H.linear.map_zero]
    exact H.linear.injective.ne one_ne_zero
  have hpos : 0 < ‖H.linear 1‖ ^ 2 + ‖H.linear Complex.I‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)) (sq_nonneg _)
  apply hδ
  apply mul_right_cancel₀ hpos.ne'
  linear_combination ha / 4 - hb / 4

/-- The first example of bp:shear. Both signs of every sufficiently
small amplitude have an all-h gap uniform over the amplitude interval. -/
theorem fourth_harmonic_gap :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ → ℝ,
      (∀ h, 0 < h → 0 < d h) ∧
      (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
      ∀ δ : ℝ, |δ| < η →
        (∀ t : ℝ, 0 < 1 + δ * cos (4*t)) ∧
        StrictConvex ℝ (radialBody (radius δ)) ∧
        (0 : ℂ) ∈ interior (radialBody (radius δ)) ∧
        (δ ≠ 0 → ∀ F : ℂ ≃ᵃ[ℝ] ℂ,
          radialBody (radius δ) ≠ F '' closedBall (0 : ℂ) 1) ∧
        ∃ hk : IsCompact (radialBody (radius δ)), ∀ {h : ℝ} (hh : 0 < h),
          IsSelfAdjoint (localization hh hk) ∧
          spectrum ℂ (localization hh hk) =
            (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
          (spectrum ℝ (localization hh hk)).Nonempty ∧
          sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h := by
  have hs : log 2 / 2 < 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨ε, hε, d, hd, hform, hstrip⟩ := positive_strip hs
  refine ⟨ε / exp 4, by positivity, d, hd, hform, ?_⟩
  intro δ hδ
  have herr (z : ℂ) (hz : |z.im| < 1) : ‖radius δ z - 1‖ ≤ ε :=
    (strip_bound hz).trans ((lt_div_iff₀ (exp_pos _)).mp hδ).le
  obtain ⟨hr, hf, _, hc, _, h0, hk, hspec⟩ :=
    hstrip (radius δ) (fun z _ => periodic δ z) (by unfold radius; fun_prop)
      (fun t => by rw [radius_real, Complex.ofReal_im]) herr
  refine ⟨?_, hc, h0, fun hn => not_ellipse hn hf, hk, hspec⟩
  intro t
  simpa only [radius_real, Complex.ofReal_re] using (hr t).1

#print axioms radius_real
#print axioms not_ellipse
#print axioms fourth_harmonic_gap
end Wigner.Strip.Fourth
