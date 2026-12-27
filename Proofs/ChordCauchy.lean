module
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# A uniform Cauchy estimate for the angular radius

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's `research/manuscript/planar/strip.tex` lines 81-91 at
917b7d15a144a88635255775a3778744661b182d.
-/

open Metric
noncomputable section
namespace Wigner.Strip.Chord

/-- Apply the Cauchy estimate to the perturbation of the unit radius. -/
theorem strip_deriv_le {f : ℂ → ℂ} {s ε d : ℝ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f {u : ℂ | |u.im| < s})
    (he : ∀ u : ℂ, |u.im| < s → ‖f u - 1‖ ≤ ε)
    (hd : 0 < d) (hz : |z.im| + d < s) :
    ‖deriv f z‖ ≤ ε / d := by
  have hball : closedBall z d ⊆ {u : ℂ | |u.im| < s} := by
    intro u hu
    calc
      |u.im| = |z.im + (u - z).im| := by rw [Complex.sub_im, add_sub_cancel]
      _ ≤ |z.im| + |(u - z).im| := abs_add_le _ _
      _ ≤ |z.im| + d := add_le_add le_rfl
        ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hu))
      _ < s := hz
  rw [← deriv_sub_const (f := f) 1]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    ((hf.differentiableOn.sub_const 1).diffContOnCl_ball hball)
    (fun u hu => he u (hball (sphere_subset_closedBall hu)))

/-- The imaginary part of the shifted angle depends only on the modulus of
`w`, so the estimate holds even on the cut of the principal logarithm. -/
theorem log_shift_margin {t w : ℂ} {σ η d s : ℝ} (ht : |t.im| < σ)
    (hw₁ : Real.exp (-η) ≤ ‖w‖) (hw₂ : ‖w‖ ≤ Real.exp η)
    (hs : σ + η + d < s) :
    |(t - Complex.I * Complex.log w).im| + d < s := by
  have hw : 0 < ‖w‖ := (Real.exp_pos _).trans_le hw₁
  have hlog : |Real.log ‖w‖| ≤ η :=
    abs_le.mpr ⟨(Real.le_log_iff_exp_le hw).mpr hw₁, (Real.log_le_iff_le_exp hw).mpr hw₂⟩
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, Complex.log_re]
  exact (add_le_add ((abs_sub _ _).trans (add_le_add ht.le hlog)) le_rfl).trans_lt hs

#print axioms strip_deriv_le
#print axioms log_shift_margin
end Wigner.Strip.Chord
