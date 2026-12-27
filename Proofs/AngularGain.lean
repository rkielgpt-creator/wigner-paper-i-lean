module
public import MehlerCoefficient

@[expose] public section

/-!
# Real-analytic specialization of the angular strip comparison

Here V and W denote squared radii.  The action uses its actual supremum,
including the vacuum case, and the coefficient is evaluated at arbitrary
complex phase-space coordinates with the planar normalization.
-/

noncomputable section

namespace Wigner.Fock

open Real Set
open Wigner.Strip

def decay : Decay ℝ where
  E t := exp (-2*t)
  at_zero := by simp
  add r s := by rw [mul_add, exp_add]
  pos _ := exp_pos _
  decreases := by intro r s hrs; exact exp_lt_exp.mpr (by linarith)

def critical : ℝ := log 2 / 2

theorem critical_eq : 2 * decay.E critical = 1 := by
  change 2 * exp (-2 * (log 2 / 2)) = 1
  rw [show -2 * (log 2 / 2) = -log 2 by ring, exp_neg, exp_log (by norm_num)]
  norm_num

theorem tangent (t : ℝ) : 1 - 2*t ≤ decay.E t := by
  change _ ≤ exp (-2*t)
  linarith only [add_one_le_exp (-2*t)]

theorem slope_eq (t : ℝ) : slope (decay.E t) = tanh t := by
  change (1 - exp (-2*t)) / (1 + exp (-2*t)) = tanh t
  rw [tanh_eq, show -2*t = -t + -t by ring, exp_add, exp_neg]
  have ht := exp_pos t
  field_simp

/-- The action at squared radius V and energy a. -/
def cost (V a : ℝ) : ℝ := sSup ((fun t : ℝ => V * tanh t - 2*a*t) '' Ici 0)

theorem cost_approachable (V a : ℝ) : decay.Approachable V a (cost V a) := by
  intro ε hε
  have hne : ((fun t : ℝ => V * tanh t - 2*a*t) '' Ici (0 : ℝ)).Nonempty :=
    ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨u, ⟨p,hp,rfl⟩,hu⟩ := exists_lt_of_lt_csSup hne
    (show cost V a - ε < cost V a from sub_lt_self _ hε)
  refine ⟨p,hp,?_⟩
  rw [Decay.action, slope_eq]
  exact hu.le

/-- Scaled complex coordinate corresponding to z = q + ip. -/
def phase (h : ℝ) (z : ℂ) : ℂ := (√(2/h) : ℂ) * z

theorem phase_sq {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖phase h z‖ ^ 2 = 2/h * ‖z‖ ^ 2 := by
  rw [phase, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- The normalized (n,m)-coefficient of the planar Hermite generating function. -/
def cross (h : ℝ) (z : ℂ) (n m : ℕ) : ℂ :=
  ((√(n.factorial : ℝ) / √(m.factorial : ℝ) / (π * h) : ℝ) : ℂ) *
    coeff (column (phase h z) m) n

theorem cross_sq (h : ℝ) (z : ℂ) (n m : ℕ) :
    ‖cross h z n m‖ ^ 2 = ((π * h) ^ 2)⁻¹ *
      (‖coeff (column (phase h z) m) n‖ ^ 2 * n.factorial / m.factorial) := by
  rw [cross, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

theorem cross_mehler {h : ℝ} (hh : 0 < h) (z : ℂ) (n m : ℕ) :
    decay.MehlerTerm h (‖z‖ ^ 2) ((π*h)^2)⁻¹ (‖cross h z n m‖ ^ 2) n m := by
  intro t u ht hu
  have hxy := decay.product_below_one (show 0 < t+u by positivity)
  have H := mehler_one (decay.pos t) (decay.pos u).le hxy (phase h z) n m
  have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ ((π*h)^2)⁻¹ by positivity)
  rw [phase_sq hh, show -(2/h * ‖z‖^2) * pair (decay.E t) (decay.E u) =
      -2 * (‖z‖ ^ 2 * pair (decay.E t) (decay.E u) / h) by ring] at H'
  rw [cross_sq, decay.add]
  apply le_trans _ H'
  exact le_of_eq (by ring)

/-- Uniform angular and radial gain including the vacuum.  The positive
constants are independent of h, z, n, m, and the cost is the actual action. -/
theorem angular_gain {V W σ : ℝ} (hV : 0 ≤ V) (hVW : V < W) (hσ : critical < σ) :
    ∃ d δ κ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < κ ∧ 0 < exp (-2*(σ-critical)) ∧
      exp (-2*(σ-critical)) < 1 ∧
      ∀ (n m : ℕ) (h : ℝ) (z : ℂ), n ≤ m → 0 < h → 2*((n:ℝ)*h) ≤ V → W ≤ ‖z‖ ^ 2 →
      d * ‖cross h z n m‖ ^ 2 * exp (-2*σ) ^ (m-n) ≤
        ((π*h)^2)⁻¹ * exp (-2 * (((cost V (n*h) + cost V (m*h))/2 +
          δ + κ*(‖z‖ ^ 2 - W)) / h)) * exp (-2*(σ-critical)) ^ (m-n) := by
  obtain ⟨d,δ,κ,hd,hδ,hκ,hq,hq',H⟩ := decay.mehler_gain hV hVW critical_eq hσ tangent
  refine ⟨d,δ,κ,hd,hδ,hκ,hq,hq',?_⟩
  intro n m h z hnm hh hcut hz
  exact H n m h _ _ _ _ _ hnm hh hcut hz (by positivity) (by positivity)
    (cost_approachable _ _) (cost_approachable _ _) (cross_mehler hh z n m)

#print axioms cost_approachable
#print axioms cross_mehler
#print axioms angular_gain

end Wigner.Fock
