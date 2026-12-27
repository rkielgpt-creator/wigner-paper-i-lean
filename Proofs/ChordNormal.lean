module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Outward normal angle of a polar curve

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 68-72.
-/

noncomputable section
namespace Wigner.Strip.Chord

/-- A continuous choice of angle for the outward normal when the radius is
positive and continuously differentiable. -/
def normalAngle (r : ℝ → ℝ) (t : ℝ) := t - Real.arctan (deriv r t / r t)

variable {r : ℝ → ℝ}

/-- The numerator of the derivative is the polar curvature numerator. -/
theorem normalAngle_hasDerivAt (h : Differentiable ℝ r) (hd : Differentiable ℝ (deriv r))
    {t : ℝ} (ht : 0 < r t) :
    HasDerivAt (normalAngle r)
      ((r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) /
        (r t ^ 2 + deriv r t ^ 2)) t := by
  have ha := ((hd t).hasDerivAt.div (h t).hasDerivAt ht.ne').arctan
  convert (hasDerivAt_id' t).sub ha using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Positive curvature makes the lifted normal angle strictly increasing. -/
theorem normal_increasing (h : Differentiable ℝ r) (hd : Differentiable ℝ (deriv r))
    (hc : ∀ t, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) :
    StrictMono (normalAngle r) := by
  apply strictMono_of_deriv_pos
  intro t
  obtain ⟨ht,hk⟩ := hc t
  rw [(normalAngle_hasDerivAt h hd ht).deriv]
  exact div_pos hk (by positivity)

/-- The lifted normal turns once per period of the radius. -/
theorem normal_period (hp : Function.Periodic r (2 * Real.pi)) (t : ℝ) :
    normalAngle r (t + 2 * Real.pi) = normalAngle r t + 2 * Real.pi := by
  have hd : deriv r (t + 2 * Real.pi) = deriv r t := by
    rw [← deriv_comp_add_const, show (fun x => r (x + 2 * Real.pi)) = r from funext hp]
  rw [normalAngle, normalAngle, hp t, hd]
  ring

/-- The derivative of a projection is the signed sine of the angle with
the normal, multiplied by the positive speed of the curve. -/
theorem normal_deriv (h : Differentiable ℝ r) {t : ℝ} (ht : 0 < r t) (a : ℝ) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun x => r x * Real.cos (x - a))
      (-c * Real.sin (normalAngle r t - a)) t := by
  refine ⟨r t * Real.sqrt (1 + (deriv r t / r t) ^ 2), by positivity, ?_⟩
  convert (h t).hasDerivAt.mul ((Real.hasDerivAt_cos (t - a)).comp_sub_const t a) using 1
  rw [normalAngle, sub_right_comm, Real.sin_sub, Real.sin_arctan, Real.cos_arctan]
  field_simp
  ring

#print axioms normalAngle_hasDerivAt
#print axioms normal_increasing
#print axioms normal_period
#print axioms normal_deriv

end Wigner.Strip.Chord
