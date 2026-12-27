module
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# From polynomial upper growth on the real line to an entire polynomial

Paper I, Theorem 3.2, after (3.5). The Borel-Carathéodory bound on
the disk of twice the radius gives the complex norm estimate needed
for the polynomial-growth form of Liouville's theorem.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Bornology Asymptotics Filter Metric

theorem polynomial_of_vertical_growth {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hv : ∀ x y : ℝ, (F ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ (F x).re)
    {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x : ℝ, (F x).re ≤ C * (1 + |x|) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ F = p.eval := by
  apply hF.exists_eq_polynomial_eval_of_isBigO_pow
  refine isBigO_iff.mpr ⟨2 * C * 3 ^ n + 3 * ‖F 0‖, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have hp : 0 < ‖z‖ := one_pos.trans_le hz
  let M := C * (3 * ‖z‖) ^ n
  have hm : 0 < M := by unfold M; positivity
  have hb : Set.MapsTo F (ball 0 (2 * ‖z‖)) {w | w.re ≤ M} := by
    intro w hw
    have h := hv w.re w.im
    rw [Complex.re_add_im] at h
    refine h.trans ((hg _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ n) hC.le))
    linarith [mem_ball_zero_iff.mp hw, Complex.abs_re_le_norm w]
  have h := Complex.borelCaratheodory hm hF.differentiableOn hb (by positivity)
    (show z ∈ ball 0 (2 * ‖z‖) by rw [mem_ball_zero_iff]; linarith)
  calc
    ‖F z‖ ≤ _ := h
    _ = 2 * M + 3 * ‖F 0‖ := by
      rw [show 2 * ‖z‖ - ‖z‖ = ‖z‖ by ring]
      field_simp
      ring
    _ ≤ 2 * M + 3 * ‖F 0‖ * ‖z‖ ^ n := by
      exact add_le_add_right (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hz)) _
    _ = (2 * C * 3 ^ n + 3 * ‖F 0‖) * ‖z ^ n‖ := by
      rw [norm_pow]
      unfold M
      ring

#print axioms polynomial_of_vertical_growth
end Wigner.NegativeCorrection
