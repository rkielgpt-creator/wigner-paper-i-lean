module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pulling a periodic radius back to an annulus

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's proof of `bp:continuation` in `research/manuscript/planar/strip.tex`
lines 81-91 at 917b7d15a144a88635255775a3778744661b182d.

The normalized coordinate `z / w` is near one at any nonzero base point
`w`. Its principal logarithm gives a local holomorphic branch even when
`w` itself is on the negative real axis.
-/

open Complex Filter
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

/-- The radius in the angular coordinate relative to the direction `t`. -/
def polarLift (f : ℂ → ℂ) (t w : ℂ) := f (t - I * log w)

variable {f : ℂ → ℂ} {s : ℝ} {t w : ℂ}

/-- Any logarithm of `w` gives the same lifted radius. -/
theorem polarLift_eq_of_exp_eq {z : ℂ} (hp : Function.Periodic f (2 * Real.pi))
    (hz : exp z = w) : polarLift f t w = f (t - I * z) := by
  obtain ⟨n, hn⟩ := log_exp_exists z
  rw [polarLift, ← hz, hn]
  have he : t - I * (z + n * (2 * Real.pi * I)) = t - I * z + n * (2 * Real.pi) := by
    calc
      _ = t - I * z - n * (2 * Real.pi) * (I * I) := by ring
      _ = _ := by rw [I_mul_I, mul_neg_one, sub_neg_eq_add]
  rw [he]
  exact hp.int_mul n _

private def logBranch (w z : ℂ) := log w + log (z / w)

private lemma logBranch_self (hw : w ≠ 0) : logBranch w w = log w := by
  simp [logBranch, hw]

private lemma polarLift_branch {z : ℂ} (hp : Function.Periodic f (2 * Real.pi))
    (hw : w ≠ 0) (hz : z ≠ 0) : polarLift f t z = f (t - I * logBranch w z) := by
  apply polarLift_eq_of_exp_eq hp
  rw [logBranch, exp_add, exp_log hw, exp_log (div_ne_zero hz hw), mul_div_cancel₀ _ hw]

/-- Joint analyticity holds across the cut of the principal logarithm. -/
theorem analyticAt_polarLift (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hw : w ≠ 0)
    (hmem : |(t - I * log w).im| < s) :
    AnalyticAt ℂ (Function.uncurry (polarLift f)) (t,w) := by
  have hr : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2 / w) (t,w) :=
    analyticAt_snd.fun_div analyticAt_const hw
  have hb : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 - I * logBranch w p.2) (t,w) :=
    analyticAt_fst.fun_sub (analyticAt_const.fun_mul
      (analyticAt_const.fun_add (hr.clog (by simp [hw]))))
  apply ((hf _ hmem).comp_of_eq hb (by rw [logBranch_self hw])).congr
  filter_upwards [continuousAt_snd.eventually_ne hw] with p hpz
  exact (polarLift_branch hp hw hpz).symm

/-- Differentiating the lift with respect to the angular variable. -/
theorem hasDerivAt_polarLift (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hw : w ≠ 0)
    (hmem : |(t - I * log w).im| < s) :
    HasDerivAt (polarLift f t) (deriv f (t - I * log w) * (-I / w)) w := by
  have hb : HasDerivAt (logBranch w) (1 / w) w := by
    have hr := ((hasDerivAt_id' w).div_const w).clog (by simp [hw])
    rw [div_self hw, div_one] at hr
    exact hr.const_add (log w)
  have ha : HasDerivAt (fun z => t - I * logBranch w z) (-I / w) w := by
    simpa only [← mul_div_assoc, mul_one, neg_div] using (hb.const_mul I).const_sub t
  have hd := (hf (t - I * log w) hmem).differentiableAt.hasDerivAt
  apply (hd.comp_of_eq w ha (by rw [logBranch_self hw])).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hw] with z hz
  exact polarLift_branch hp hw hz

theorem deriv_polarLift (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hw : w ≠ 0)
    (hmem : |(t - I * log w).im| < s) :
    deriv (polarLift f t) w = deriv f (t - I * log w) * (-I / w) :=
  (hasDerivAt_polarLift hp hf hw hmem).deriv

#print axioms polarLift_eq_of_exp_eq
#print axioms analyticAt_polarLift
#print axioms deriv_polarLift

end Wigner.Strip.Chord
