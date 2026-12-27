module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import AngularDecay
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
Contour shift for the angular Fourier coefficient in bp:angular.
Real periodicity suffices. Analytic uniqueness yields equality on the
vertical sides, even at the two extreme heights of the closed band.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology
open scoped Interval

def angleBand (σ : ℝ) : Set ℂ := {z | |z.im| ≤ σ}

variable {σ M : ℝ} {f : ℂ → ℂ}

/-- The strip is unchanged by a real angular translation. -/
theorem angleBand_add {z : ℂ} (hz : z ∈ angleBand σ) (x : ℝ) :
    z + (x : ℂ) ∈ angleBand σ := by
  simpa [angleBand] using hz

theorem analytic_angleBand_add (hf : AnalyticOnNhd ℂ f (angleBand σ)) (x : ℝ) :
    AnalyticOnNhd ℂ (fun z => f (z + x)) (angleBand σ) := by
  intro z hz
  have hid : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
  have hcst : AnalyticAt ℂ (fun _ : ℂ => (x : ℂ)) z := analyticAt_const
  have htrans := hid.fun_add hcst
  exact (hf _ (angleBand_add hz x)).fun_comp (f := fun y : ℂ => y + x) htrans

/-- Equality after a period on the real axis propagates to the full band. -/
theorem angleBand_period (hσ : 0 ≤ σ) (hf : AnalyticOnNhd ℂ f (angleBand σ))
    (hp : Function.Periodic (fun t : ℝ => f t) (2 * π)) :
    ∀ z ∈ angleBand σ, f (z + ↑(2 * π)) = f z := by
  have hc : Convex ℝ (angleBand σ) := by
    have he : angleBand σ = Complex.imCLM.toLinearMap ⁻¹' Icc (-σ) σ := by
      ext z
      simp [angleBand, abs_le]
    rw [he]
    exact (convex_Icc (-σ) σ).linear_preimage Complex.imCLM.toLinearMap
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have hg := analytic_angleBand_add hf (2 * π)
  refine hg.eqOn_of_preconnected_of_frequently_eq hf hc.isPreconnected
    (show (0 : ℂ) ∈ angleBand σ by simpa [angleBand] using hσ) (ht.frequently ?_)
  apply Eventually.frequently
  filter_upwards with t
  rw [← Complex.ofReal_add]
  exact hp t

private lemma exp_period (j : ℤ) (z : ℂ) :
    Complex.exp (-(j : ℂ) * (z + ↑(2 * π)) * Complex.I) =
      Complex.exp (-(j : ℂ) * z * Complex.I) := by
  rw [show -(j : ℂ) * (z + ↑(2 * π)) * Complex.I =
      -(j : ℂ) * z * Complex.I + ((-j : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact shift by a signed height, with cancellation of the vertical sides. -/
theorem angular_contour_shift (hf : AnalyticOnNhd ℂ f (angleBand σ))
    (hp : Function.Periodic (fun t : ℝ => f t) (2 * π)) (j : ℤ) {v : ℝ} (hv : |v| ≤ σ) :
    (∫ t in Ioo (-π) π, Complex.exp (-(j : ℂ) * t * Complex.I) * f t) =
      ∫ t in Ioo (-π) π, Complex.exp (-(j : ℂ) * (t + v * Complex.I) * Complex.I) *
        f (t + v * Complex.I) := by
  let F (z : ℂ) := Complex.exp (-(j : ℂ) * z * Complex.I) * f z
  have hσ := (abs_nonneg _).trans hv
  have hsub : [[(0 : ℝ), v]] ⊆ Icc (-σ) σ :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr hσ, hσ⟩ (abs_le.mp hv)
  have hd : DifferentiableOn ℂ F ([[-π, π]] ×ℂ [[0, v]]) := by
    refine DifferentiableOn.mul (by fun_prop) (hf.differentiableOn.mono ?_)
    intro z hz
    exact abs_le.mpr (hsub hz.2)
  have hside : (∫ y : ℝ in 0..v, F (π + y * Complex.I)) =
      ∫ y : ℝ in 0..v, F (↑(-π) + y * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    let z : ℂ := ↑(-π) + y * Complex.I
    have hz : z ∈ angleBand σ := by
      simpa [z, angleBand] using abs_le.mpr (hsub hy)
    have he : (π : ℂ) + y * Complex.I = z + ↑(2 * π) := by unfold z; push_cast; ring
    dsimp only
    rw [he]
    exact congrArg₂ (· * ·) (exp_period j z) (angleBand_period hσ hf hp z hz)
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨-π, 0⟩ ⟨π, v⟩ hd
  dsimp only at hc
  rw [hside, add_sub_cancel_right, sub_eq_zero] at hc
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, F,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo] using hc

/-- Uniform bound on a normalized angular integral. -/
theorem norm_angular_average_le {g : ℝ → ℂ} (hb : ∀ t, ‖g t‖ ≤ M) :
    ‖(2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, g t‖ ≤ M := by
  have hi : IntegrableOn (fun _ => M) (Ioo (-π) π) := integrableOn_const
  have hπ : 0 < 2 * π := by positivity
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le, inv_mul_le_iff₀ hπ]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hb)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith), smul_eq_mul]
  ring

theorem norm_angular_phase (j : ℤ) (z : ℂ) :
    ‖Complex.exp (-(j : ℂ) * z * Complex.I)‖ = exp (j * z.im) := by
  rw [Complex.norm_exp, Complex.mul_I_re]
  simp

/-- Both signs of the frequency, with no loss in the width or constant. -/
theorem angular_contour_bound (hσ : 0 ≤ σ) (hf : AnalyticOnNhd ℂ f (angleBand σ))
    (hp : Function.Periodic (fun t : ℝ => f t) (2 * π))
    (hb : ∀ z ∈ angleBand σ, ‖f z‖ ≤ M) (j : ℤ) :
    ‖(2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, Complex.exp (-(j : ℂ) * t * Complex.I) * f t‖ ≤
      M * exp (-σ * |(j : ℝ)|) := by
  let v := if (0 : ℝ) ≤ j then -σ else σ
  have hv : |v| ≤ σ := by unfold v; split <;> simp [abs_of_nonneg hσ]
  have he : (j : ℝ) * v = -σ * |(j : ℝ)| := by
    unfold v
    split_ifs with hj
    · rw [abs_of_nonneg hj, mul_comm]
    · rw [abs_of_neg (not_le.mp hj)]
      ring
  rw [angular_contour_shift hf hp j hv]
  apply norm_angular_average_le
  intro t
  have hz : (t : ℂ) + v * Complex.I ∈ angleBand σ := by simpa [angleBand] using hv
  rw [norm_mul, norm_angular_phase, mul_comm]
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
    zero_add, he] using mul_le_mul_of_nonneg_right (hb _ hz)
      (exp_pos ((j : ℝ) * ((t : ℂ) + v * Complex.I).im)).le

#print axioms angleBand_period
#print axioms angular_contour_shift
#print axioms angular_contour_bound

end Wigner.Strip.Interior
