module
public import SupportJet
public import OvalPeriod

@[expose] public section

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's exponential.tex 267-281. Account 5 supplies the actual projection gap.
The tangent at the support point gives one branch on each side of a
separating normal below the central value.
-/
noncomputable section
namespace Wigner.Fock
open Real Set
variable {K : Set ℂ} {σ : ℝ}

theorem ovalGap_tangent_le (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) (a b : ℝ) :
    ovalGap K z (a+b) ≤ cos b * ovalGap K z a + sin b * deriv (ovalGap K z) a := by
  refine (ovalGap_le hK (ovalSupport_spec hK hne a).1 z (a+b)).trans_eq ?_
  rw [ovalGap_eq_lineProjection hK hne z a, (ovalGap_hasDerivAt hK hne hs z a).deriv]
  simp only [lineProjection, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  ring

theorem ovalGap_oriented_le (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) (θ t r : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ovalGap K z (θ+σ*r) ≤ cos (r-t) * ovalGap K z (θ+σ*t) +
      sin (r-t) * (σ * deriv (ovalGap K z) (θ+σ*t)) := by
  have h := ovalGap_tangent_le hK hne hs z (θ+σ*t) (σ*(r-t))
  rw [show θ+σ*t+σ*(r-t) = θ+σ*r by ring] at h
  rcases hσ with rfl|rfl <;> simpa only [one_mul, neg_one_mul, sin_neg, cos_neg,
    neg_mul, mul_neg] using h

/-- Each positive level strictly below the central value occurs at most
once per side. The positive side arc lies within a quarter turn when
the direction comes from the nearest point. -/
theorem ovalGap_cap_strictAnti (hK : IsCompact K) (hne : K.Nonempty)
    (hs : StrictConvex ℝ K) (z : ℂ) (θ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    StrictAntiOn (fun t => ovalGap K z (θ+σ*t))
      {t ∈ Icc 0 (π/2) | 0 < ovalGap K z (θ+σ*t) ∧
        ovalGap K z (θ+σ*t) < ovalGap K z θ} := by
  intro t ht r hr htr
  have hp := ht.2.1
  have hu := ht.2.2
  have he : 0 < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; simp at hu)
  have hrπ := hr.1.2
  have hπ := Real.pi_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr htr) (by linarith)
  have ht' := Real.sin_pos_of_pos_of_lt_pi he (by linarith)
  have h := ovalGap_oriented_le hK hne hs z θ t 0 hσ
  simp only [mul_zero,add_zero,zero_sub,cos_neg,sin_neg,neg_mul] at h
  have hd : σ * deriv (ovalGap K z) (θ+σ*t) < 0 := by
    apply neg_of_mul_neg_right _ ht'.le
    linarith [mul_le_mul_of_nonneg_right (Real.cos_le_one t) hp.le]
  refine (ovalGap_oriented_le hK hne hs z θ t r hσ).trans_lt ?_
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hsin hd)).trans_le
    (by simpa using mul_le_mul_of_nonneg_right (Real.cos_le_one (r-t)) hp.le)
#print axioms ovalGap_cap_strictAnti
end Wigner.Fock
