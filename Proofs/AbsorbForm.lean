module
public import AngularDecayForm
public import DiskContinuation

@[expose] public section

/-! The positive operator inequality from real chord geometry and a local zero germ. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock

private lemma absorb_real {a d e x : ℝ} {g : ℂ} (hd : 0 ≤ d)
    (hs : g.re + 1/2 * d ≤ a - x) (he : ‖g‖ ≤ e * d) (hc : e ≤ 1/4) :
    x + 1/4 * d ≤ a := by
  have hle := he.trans (mul_le_mul_of_nonneg_right hc hd)
  linarith only [hs, (abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1]

theorem absorb_form {σ r R : ℝ} (hr : 0 < r) (hR : r < R) (hs : critical < σ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/2 ∧ ∀ {w : ℝ × ℝ → ℂ} {M : ℝ}, M ≤ τ →
      Measurable w → (∀ p, ‖w p‖ ≤ M) →
      (∀ z : ℂ, ‖z‖ < R → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) {G : WaveSpace →L[ℂ] WaveSpace},
      Represents h (ridgeAverage w) G → ∀ f : WaveSpace, ∀ x : ℝ,
      (inner ℂ f (G f)).re + 1/2 * quadratureTail hh r f ≤ ‖f‖^2 - x →
      x + 1/4 * quadratureTail hh r f ≤ ‖f‖^2 := by
  obtain ⟨C,hC,hoF⟩ := angular_form_represented hr.le hR hs
  refine ⟨min (1/2) ((1/4)/C), by positivity, min_le_left _ _, ?_⟩
  intro w M hsmall hw hm hz hdec h hh G hT f x hsplit
  have hbnd := hoF hw hm hz hdec hh hT f
  obtain ⟨c,hc,hq⟩ := quadrature_coercive hr.le hR
  have h0 : 0 ≤ quadratureTail hh r f := le_trans (by positivity) (hq hh f).1
  have hcst : C * M ≤ 1/4 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact (le_min_iff.mp hsmall).2
  exact absorb_real h0 hsplit hbnd hcst

#print axioms absorb_form
end Wigner.Strip.Interior
