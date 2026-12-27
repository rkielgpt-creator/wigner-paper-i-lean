module
public import ChordBody

@[expose] public section

/-!
# The polar curve is the regular boundary of the radial body

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 68-72. The speed and determinant
calculation generalizes Account 5's EndpointCurve.lean at 55574d6b,
lines 97-124, to arbitrary twice differentiable radial traces.
-/

open Set Metric Real
noncomputable section
namespace Wigner.Strip.Chord

variable {f : ℂ → ℂ} {c : ℝ}

/-- A positive point on a ray can only come from the specified direction.
The periodic lift identifies the radii even across the argument cut. -/
theorem radius_le_of_mem_radialBody (hp : Function.Periodic f (2 * π))
    (hr : ∀ t : ℝ, 0 < (f t).re) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hz : (ρ : ℂ) * circleMap 0 1 θ ∈ radialBody f) : ρ ≤ (f θ).re := by
  obtain ⟨φ,u,hu,he⟩ := hz
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul] at he
  have hw : ρ = u * (f φ).re := by
    simpa only [norm_mul, Complex.norm_real, norm_circleMap_zero, abs_one, mul_one,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (mul_nonneg hu.1 (hr φ).le)]
      using congrArg norm he
  have hd : circleMap 0 1 θ = circleMap 0 1 φ := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne')
    rw [he, hw]
  have hl (a : ℝ) : polarLift f 0 (circleMap 0 1 a) = f a := by
    have hz : Complex.exp (a * Complex.I) = circleMap 0 1 a := by simp [circleMap_zero]
    rw [polarLift_eq_of_exp_eq hp hz, mul_left_comm, Complex.I_mul_I]
    simp
  have heq : f θ = f φ := by rw [← hl θ, hd, hl φ]
  rw [hw, heq]
  exact mul_le_of_le_one_left (hr φ).le hu.2

/-- The endpoint on each ray lies on the frontier, since every neighborhood
contains a point farther along the same ray. -/
theorem polarPoint_mem_frontier (hp : Function.Periodic f (2 * π))
    (hr : ∀ t : ℝ, 0 < (f t).re) (θ : ℝ) :
    polarPoint f θ ∈ frontier (radialBody f) := by
  refine ⟨subset_closure (polarPoint_mem_radialBody f θ), ?_⟩
  intro hin
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hin)
  have hout : (((f θ).re + ε/2 : ℝ) : ℂ) * circleMap 0 1 θ ∈ ball (polarPoint f θ) ε := by
    rw [mem_ball, dist_eq_norm, polarPoint, ← sub_mul, ← Complex.ofReal_sub,
      add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_circleMap_zero, abs_one, mul_one]
    exact half_lt_self hε
  exact (not_le.mpr (lt_add_of_pos_right _ (half_pos hε)))
    (radius_le_of_mem_radialBody hp hr (add_pos (hr θ) (half_pos hε)) (hb hout))

/-- The range of the full real parametrization is exactly the frontier. -/
theorem range_polarPoint (hp : Function.Periodic f (2 * π))
    (hf : Continuous (fun t : ℝ => (f t).re)) (hc : 0 < c) (hl : ∀ t : ℝ, c ≤ (f t).re)
    (hconv : Convex ℝ (radialBody f)) :
    range (polarPoint f) = frontier (radialBody f) := by
  refine Subset.antisymm ?_ (fun _ => exists_polarPoint_of_mem_frontier hp hf hc hl hconv)
  rintro _ ⟨θ,rfl⟩
  exact polarPoint_mem_frontier hp (fun t => hc.trans_le (hl t)) θ

/-- Cartesian speed squared and the determinant of the velocity and acceleration
in terms of the radius and its derivatives. -/
theorem polarPoint_speed_det :
    let r := fun t : ℝ => (f t).re
    Differentiable ℝ r → Differentiable ℝ (deriv r) → ∀ t : ℝ,
    let X := fun x => (polarPoint f x).re
    let Y := fun x => (polarPoint f x).im
    (deriv X t)^2 + (deriv Y t)^2 = r t ^ 2 + (deriv r t)^2 ∧
      deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t =
        r t ^ 2 + 2 * (deriv r t)^2 - r t * deriv (deriv r) t := by
  intro r h hd t X Y
  have hX : X = r * cos := by
    funext x
    simp [X, polarPoint, circleMap_zero_re, r]
  have hY : Y = r * sin := by
    funext x
    simp [Y, polarPoint, circleMap_zero_im, r]
  have hx : deriv X = deriv r * cos - r * sin := by
    rw [hX]
    funext x
    rw [((h x).hasDerivAt.mul (hasDerivAt_cos x)).deriv]
    simp only [Pi.sub_apply, Pi.mul_apply, mul_neg, sub_eq_add_neg]
  have hy : deriv Y = deriv r * sin + r * cos := by
    rw [hY]
    funext x
    exact ((h x).hasDerivAt.mul (hasDerivAt_sin x)).deriv
  have hxx := (((hd t).hasDerivAt.mul (hasDerivAt_cos t)).sub
    ((h t).hasDerivAt.mul (hasDerivAt_sin t))).deriv
  have hyy := (((hd t).hasDerivAt.mul (hasDerivAt_sin t)).add
    ((h t).hasDerivAt.mul (hasDerivAt_cos t))).deriv
  rw [hx, hy, hxx, hyy]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  constructor
  · linarith only [congrArg (fun z => z * (r t ^ 2 + (deriv r t)^2)) (cos_sq_add_sin_sq t)]
  · linarith only [congrArg (fun z => z * (r t ^ 2 + 2 * (deriv r t)^2 -
      r t * deriv (deriv r) t)) (cos_sq_add_sin_sq t)]

/-- The velocity never vanishes and the signed curvature is positive. -/
theorem polarPoint_regular :
    let r := fun t : ℝ => (f t).re
    Differentiable ℝ r → Differentiable ℝ (deriv r) →
    (∀ t, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) →
    ∀ t : ℝ,
    let X := fun x => (polarPoint f x).re
    let Y := fun x => (polarPoint f x).im
    0 < (deriv X t)^2 + (deriv Y t)^2 ∧
      0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t := by
  intro r h hd hc t X Y
  obtain ⟨hs,hdet⟩ := polarPoint_speed_det (f := f) h hd t
  obtain ⟨hr,hk⟩ := hc t
  exact ⟨hs.symm ▸ add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg (deriv r t)),
    hdet.symm ▸ hk⟩

#print axioms radius_le_of_mem_radialBody
#print axioms polarPoint_mem_frontier
#print axioms range_polarPoint
#print axioms polarPoint_speed_det
#print axioms polarPoint_regular

end Wigner.Strip.Chord
