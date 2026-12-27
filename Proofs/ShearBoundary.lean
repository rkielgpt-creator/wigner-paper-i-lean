module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PlanarShearGeometry

@[expose] public section

/-!
# The analytic boundary of the sheared disk

OUR-ADAPTATION of the geometric paragraph in the Astra 6.3 rigidity
researcher's `research/planar-quadratic-shear-all-dilations.md`
(ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289). The angular parametrization
of `ShearAffinePerimeter` covers the topological frontier exactly once
on the half-open interval. The determinant is computed from the first
and second derivatives of this very curve.
-/

noncomputable section

open Real Set

namespace Wigner.Shear

def curve (ε t : ℝ) : ℝ × ℝ := (cos t, height ε t)

theorem curve_periodic (ε : ℝ) : Function.Periodic (curve ε) (2 * π) := by
  intro t
  simp [curve, height]

theorem curve_analytic (ε : ℝ) : AnalyticOnNhd ℝ (curve ε) univ := by
  unfold curve height
  fun_prop

theorem frontier_iff (ε : ℝ) (z : ℝ × ℝ) :
    z ∈ frontier (oval ε) ↔ z.1 ^ 2 + (z.2 - ε * z.1 ^ 2) ^ 2 = 1 := by
  rw [frontier, (isCompact_oval ε).isClosed.closure_eq, mem_sdiff]
  constructor
  · rintro ⟨hz, hn⟩
    refine le_antisymm hz (le_of_not_gt ?_)
    intro h
    have hs : {w : ℝ × ℝ | w.1 ^ 2 + (w.2 - ε * w.1 ^ 2) ^ 2 < 1} ⊆ oval ε :=
      fun w hw => show w.1 ^ 2 + (w.2 - ε * w.1 ^ 2) ^ 2 ≤ 1 from le_of_lt hw
    exact hn (interior_maximal hs (isOpen_lt (by fun_prop) continuous_const) h)
  · intro he
    refine ⟨he.le, ?_⟩
    intro hi
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    have hshift (v : ℝ) (hv : |v| < δ) :
        z.1 ^ 2 + (z.2 + v - ε * z.1 ^ 2) ^ 2 ≤ 1 := by
      apply hb (a := (z.1, z.2 + v))
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ⟨hδ, hv⟩
    have hh : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
    have hp := hshift _ hh
    have hm := hshift (-(δ / 2)) (by rw [abs_neg]; exact hh)
    linarith only [he, hp, hm, sq_pos_of_pos hδ]

private theorem unit_circle_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Ico 0 (2 * π), cos t = x ∧ sin t = y := by
  have hx := abs_le.mp ((sq_le_one_iff_abs_le_one x).mp (by linarith [sq_nonneg y]))
  have hc := cos_arccos hx.1 hx.2
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨arccos x, ⟨arccos_nonneg x, by linarith [arccos_le_pi x, pi_pos]⟩,
      hc, hs.trans (abs_of_nonneg hy)⟩
  · have hx' : x < 1 := lt_of_le_of_ne hx.2 (by
      intro he
      rw [he] at h
      linarith [sq_pos_of_ne_zero hy.ne])
    refine ⟨2 * π - arccos x,
      ⟨by linarith [arccos_le_pi x, pi_pos], by linarith [arccos_pos.mpr hx']⟩, ?_, ?_⟩
    · rw [cos_two_pi_sub, hc]
    · rw [sin_two_pi_sub, hs, abs_of_neg hy, neg_neg]

/-- A single half-open period traces the whole frontier without repetitions. -/
theorem curve_bijOn (ε : ℝ) : BijOn (curve ε) (Ico 0 (2 * π)) (frontier (oval ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    rw [frontier_iff]
    exact on_level ε t
  · intro s hs t ht he
    have hc : cos s = cos t := congrArg Prod.fst he
    have hy : height ε s = height ε t := congrArg Prod.snd he
    have hsin : sin s = sin t := by
      rw [height, height, hc] at hy
      exact add_right_cancel hy
    have hst : cos (s - t) = 1 := by
      rw [cos_sub, hc, hsin]
      linarith only [sin_sq_add_cos_sq t]
    apply sub_eq_zero.mp
    exact (cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).mp hst
  · intro z hz
    obtain ⟨t, ht, hc, hs⟩ := unit_circle_angle ((frontier_iff ε z).mp hz)
    refine ⟨t, ht, Prod.ext hc ?_⟩
    change height ε t = z.2
    rw [height, hc, hs, sub_add_cancel]

private theorem curve_deriv (ε : ℝ) :
    deriv (curve ε) = fun t => (deriv cos t, deriv (height ε) t) := by
  funext t
  have h : AnalyticAt ℝ (height ε) t := by unfold height; fun_prop
  exact (differentiableAt_cos.hasDerivAt.prodMk h.differentiableAt.hasDerivAt).deriv

/-- Velocity and acceleration in the plane give precisely the scalar
determinant used in the affine perimeter. -/
theorem curve_det (ε t : ℝ) :
    (deriv (curve ε) t).1 * (deriv (deriv (curve ε)) t).2 -
      (deriv (curve ε) t).2 * (deriv (deriv (curve ε)) t).1 = curvatureDet ε t := by
  have h : AnalyticAt ℝ (height ε) t := by unfold height; fun_prop
  have hc : AnalyticAt ℝ cos t := analyticAt_cos
  rw [curve_deriv, (hc.deriv.differentiableAt.hasDerivAt.prodMk
    h.deriv.differentiableAt.hasDerivAt).deriv]
  rfl

theorem curve_regular {ε : ℝ} (hε : |ε| < 1 / 2) (t : ℝ) : deriv (curve ε) t ≠ 0 := by
  intro hz
  have hp := curvatureDet_pos hε t
  rw [← curve_det, hz] at hp
  simp at hp

#print axioms curve_periodic
#print axioms curve_analytic
#print axioms frontier_iff
#print axioms curve_bijOn
#print axioms curve_det
#print axioms curve_regular

end Wigner.Shear
