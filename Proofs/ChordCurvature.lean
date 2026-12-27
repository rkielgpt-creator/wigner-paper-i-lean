module
public import ChordCauchy
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Positive curvature of the real radial trace

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's `research/manuscript/planar/strip.tex` at 5c22cd01, lines 68-72.
Two applications of the Cauchy estimate give a uniform bound on the second
derivative. This proves positivity of the curvature numerator on the real axis.
-/

open Metric
noncomputable section
namespace Wigner.Strip.Chord

/-- A radius-`d` disk about a real point leaves another radius `d` for Cauchy. -/
theorem strip_second_deriv_le {s ε d : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s})
    (he : ∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε)
    (hd : 0 < d) (hs : d + d < s) (t : ℝ) :
    ‖deriv (deriv f) t‖ ≤ ε / d / d := by
  have hm (z : ℂ) (hz : z ∈ closedBall (t : ℂ) d) : |z.im| + d < s := by
    have hi := (Complex.abs_im_le_norm (z - t)).trans (mem_closedBall_iff_norm.mp hz)
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    exact (add_le_add hi le_rfl).trans_lt hs
  have hb : closedBall (t : ℂ) d ⊆ {z : ℂ | |z.im| < s} :=
    fun z hz => (lt_add_of_pos_right _ hd).trans (hm z hz)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    (hf.deriv.differentiableOn.diffContOnCl_ball hb)
    (fun z hz => strip_deriv_le hf he hd (hm z (sphere_subset_closedBall hz)))

/-- Choose the perturbation small enough that `r > 1/2` and `r'' < 1/2`. -/
theorem strip_curvature {s : ℝ} (hs : 0 < s) :
    ∃ e : ℝ, 0 < e ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      AnalyticOnNhd ℂ f {z | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      let r := fun t : ℝ => (f t).re
      Differentiable ℝ r ∧ Differentiable ℝ (deriv r) ∧
        ∀ t : ℝ, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t := by
  let d := s / 3
  have hd : 0 < d := by unfold d; linarith
  have hgap : d + d < s := by unfold d; linarith
  refine ⟨min (1/2) (1/2 * d * d), by positivity, ?_⟩
  intro ε f _ hsmall hf he r
  obtain ⟨hε, hε'⟩ := lt_min_iff.mp hsmall
  have hm (t : ℝ) : |(t : ℂ).im| < s := by simpa using hs
  have h₁ (t : ℝ) : HasDerivAt r (deriv f t).re t :=
    (hf t (hm t)).differentiableAt.hasDerivAt.real_of_complex
  have h₂ (t : ℝ) : HasDerivAt (deriv r) (deriv (deriv f) t).re t := by
    rw [show deriv r = fun u : ℝ => (deriv f u).re from funext fun u => (h₁ u).deriv]
    exact (hf.deriv t (hm t)).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨fun t => (h₁ t).differentiableAt, fun t => (h₂ t).differentiableAt, ?_⟩
  intro t
  have hr : 1/2 < r t := by
    have h := (Complex.abs_re_le_norm (f t - 1)).trans (he t (hm t))
    rw [Complex.sub_re, Complex.one_re] at h
    unfold r
    linarith [(abs_le.mp h).1]
  have hr' : deriv (deriv r) t < 1/2 := by
    rw [(h₂ t).deriv]
    exact ((Complex.re_le_norm _).trans (strip_second_deriv_le hf he hd hgap t)).trans_lt
      ((div_lt_iff₀ hd).mpr ((div_lt_iff₀ hd).mpr hε'))
  have hp : 0 < r t := by linarith
  refine ⟨hp, ?_⟩
  have hpos := mul_pos hp (sub_pos.mpr (hr'.trans hr))
  linarith only [hpos, sq_nonneg (deriv r t)]

#print axioms strip_second_deriv_le
#print axioms strip_curvature
end Wigner.Strip.Chord
