module
public import HermiteRotation
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Fourier uniqueness on a frequency interval for a Gaussian window

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 99-105 at d453a6b7. We use Account 5's coherent
packet expansion and frequency formula (HermiteTransform), Fourier
uniqueness and Gaussian cancellation argument (HermiteBasis), and
physical L² space (HermiteRotation).
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory FourierTransform Filter Topology

/-- The packet expansion converges at every complex argument, so its
power series about the origin has infinite radius. -/
private theorem packet_integral_entire {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    AnalyticOnNhd ℂ (fun u => ∫ x : ℝ, f x * coherent h u x) Set.univ := by
  let c := fun n : ℕ => inner ℂ (hermiteLp hh n) f / (Real.sqrt n.factorial : ℂ)
  have hs (u : ℂ) : HasSum (fun n => c n * u ^ n)
      (∫ x : ℝ, f x * coherent h u x) := by
    apply (coherent_integral_hasSum hh u f).congr_fun
    intro n
    unfold c weight
    ring
  have hp : HasFPowerSeriesOnBall (fun u => ∫ x : ℝ, f x * coherent h u x)
      (.ofScalars ℂ c) 0 ⊤ := by
    refine ⟨?_, by simp, ?_⟩
    · apply le_of_eq
      symm
      apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
      intro r
      have hr : ‖((r : ℝ) : ℂ)‖ = (r : ℝ) := Complex.norm_of_nonneg r.2
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        hr] using (hs (r : ℝ)).summable.norm
    · intro u _
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs u
  simpa only [Metric.eball_top] using hp.analyticOnNhd

/-- A Gaussian-windowed L² function is determined by its Fourier
transform on any nonempty open interval. -/
theorem window_interval {h : ℝ} (hh : 0 < h) {f : WaveSpace} {a b : ℝ} (hab : a < b)
    (hz : ∀ ξ ∈ Set.Ioo a b, 𝓕 (fun x : ℝ => f x * hermite h 0 x) ξ = 0) : f = 0 := by
  let F := fun z : ℂ => ∫ x : ℝ, f x * coherent h (frequency h 1 * z) x
  have hF : AnalyticOnNhd ℂ F Set.univ :=
    (packet_integral_entire hh f).comp
      (analyticOnNhd_const.mul analyticOnNhd_id) (Set.mapsTo_univ _ _)
  have hreal (ξ : ℝ) : F ξ = Complex.exp (-(frequency h ξ)^2/2) *
      𝓕 (fun x : ℝ => f x * hermite h 0 x) ξ := by
    have hξ : frequency h 1 * (ξ : ℂ) = frequency h ξ := by
      unfold frequency
      push_cast
      ring
    unfold F
    rw [hξ, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [coherent_frequency hh, smul_eq_mul]
    ring
  obtain ⟨t, hat, htb⟩ := exists_between hab
  have hcast : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx he => hx (Complex.ofReal_injective he))
  have hzero : F = fun _ => 0 := by
    apply hF.eq_of_frequently_eq analyticOnNhd_const (z₀ := (t : ℂ))
    apply hcast.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hat htb)] with ξ hξ
    rw [hreal, hz ξ hξ, mul_zero]
  have hfull : 𝓕 (fun x : ℝ => f x * hermite h 0 x) = 0 := by
    funext ξ
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-(frequency h ξ)^2/2))
    rw [← hreal, hzero, Pi.zero_apply, mul_zero]
  have hi := (Lp.memLp f).integrable_mul (hermite_memLp hh 0)
  have h₂ : MemLp (fun x => f x * hermite h 0 x) 2 := by
    apply (((Lp.memLp f).norm).mul_const (Real.sqrt (Real.sqrt (Real.pi*h)))⁻¹).mono'
      hi.aestronglyMeasurable
    filter_upwards with x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hermite_zero_bound h x hh) (norm_nonneg _)
  have hvan := fourier_unique_L1_L2 hi h₂ hfull
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [hvan] with x hx
  exact (mul_eq_zero.mp hx).resolve_right (hermite_zero_ne hh x)

#print axioms window_interval
end Wigner.Walk
