module
public import CarrierContinuation
public import CarrierJumpRecovery

@[expose] public section

/-! One-sided Gaussian decay and local analytic continuation.
Paper I, Lemma 3.3. The radius is chosen before the density, center and
multiplicative constants. Both conclusions use the same radius. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Metric

theorem lower_cauchy_extension {h : ℝ → ℂ} {x₀ ρ c D : ℝ}
    (hm : Measurable h) (hi : Integrable h) (hc : 0 < c) (hρ : ρ < 1)
    (hg : ∀ᶠ L : ℝ in atTop, ∀ z : ℂ, ‖z-(x₀:ℂ)‖ < ρ →
      ‖gaussianH h L z‖ ≤ D * exp (-(c/2)*L)) :
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (x₀:ℂ) ρ) ∧
      ∀ z ∈ ball (x₀:ℂ) ρ, z.im < 0 → A z = cauchyH h z := by
  obtain ⟨b,hb,hbd⟩ := rawH_majorant hi hc hρ hg
  have hlow (z : ℂ) (hz : z ∈ ball (x₀:ℂ) ρ) : -1 < z.im := by
    have hu := (Complex.abs_im_le_norm (z - (x₀:ℂ))).trans_lt
      (show ‖z - (x₀:ℂ)‖ < 1 by rw [← dist_eq_norm]; exact (mem_ball.mp hz).trans hρ)
    simpa using (abs_lt.mp hu).1
  refine ⟨fun z => (2 / Complex.I) * (∫ L : ℝ in Ioi 0, rawH h L z) +
    cauchyH h (z + 2*Complex.I), ?_, ?_⟩
  · apply (differentiableOn_const _).mul (rawH_analytic_integral hm hi hb hbd) |>.add
    intro z hz
    have hn : (z + 2 * Complex.I).im ≠ 0 := by
      norm_num [Complex.mul_im]
      linarith [hlow z hz]
    exact ((cauchyH_holo hi hn).comp z
      (differentiableAt_id.add_const (2*Complex.I))).differentiableWithinAt
  · intro z hz hn
    dsimp only
    rw [rawH_laplace hi (hlow z hz) hn, ← mul_assoc,
      show (2 / Complex.I) * (Complex.I / 2) = 1 by field_simp, one_mul, sub_add_cancel]

/-- Local real data give a holomorphic trace. For complex data zero on
the left, the right-hand trace vanishes at each point of continuity. -/
theorem gaussian_local_continuation {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min 1 r ∧
      ∀ {h : ℝ → ℂ} {B C x₀ : ℝ}, Measurable h → (∀ y, ‖h y‖ ≤ B) →
      HasCompactSupport h →
      (∀ᶠ L : ℝ in atTop, ∀ x : ℝ, |x-x₀| ≤ r → ‖gaussianH h L x‖ ≤ C*exp (-c*L)) →
      ((∀ x : ℝ, |x-x₀| < r → (h x).im = 0 ∧ ContinuousAt h x) →
        ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (x₀:ℂ) ρ) ∧
          ∀ x : ℝ, |x-x₀| < ρ → H x = h x) ∧
      ((∀ x : ℝ, |x-x₀| < r → x < x₀ → h x = 0) →
        ∀ x : ℝ, x₀ < x → x < x₀+ρ → ContinuousAt h x → h x = 0) := by
  obtain ⟨ρ,hρ,hρ',H⟩ := gaussianH_eventual_disk hr hc
  refine ⟨ρ,hρ,hρ',?_⟩
  intro h B C x₀ hm hb hs hdec
  have hi : Integrable h := by
    apply (integrableOn_iff_integrable_of_support_subset
      (show Function.support h ⊆ tsupport h from subset_closure)).mp
    exact Measure.integrableOn_of_bounded hs.measure_lt_top.ne hm.aestronglyMeasurable
      (Eventually.of_forall hb)
  have hg := H (x₀ := x₀) (show 0 < max C 1 from lt_max_of_lt_right zero_lt_one) hi hb
    (hdec.mono (fun L hL x hx => (hL x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (exp_pos _).le)))
  obtain ⟨A,ha,he⟩ := lower_cauchy_extension hm hi hc (lt_min_iff.mp hρ').1 hg
  have hsmall := (lt_min_iff.mp hρ').2
  constructor
  · intro hreal
    obtain ⟨G,hG,hv⟩ := cauchy_recover_real hm hb hi hρ ha he
      (fun x hx => (hreal x (hx.trans hsmall)).1)
    exact ⟨G,hG,fun x hx => hv x hx (hreal x (hx.trans hsmall)).2⟩
  · intro hzero x hx hx' hct
    exact cauchy_recover_zero hm hb hi hρ ha he
      (fun y hy => hzero y (hy.trans hsmall)) x (by rw [abs_lt]; constructor <;> linarith) hct

#print axioms lower_cauchy_extension
#print axioms gaussian_local_continuation
end Wigner.NegativeCorrection
