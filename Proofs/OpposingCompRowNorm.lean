module
public import OpposingCompRowScale

@[expose] public section

/-! A scalar Fourier estimate controls the operator norm after
localization to a frequency and a position interval. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set FourierTransform Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d C x y : ℝ} {G : ℝ → ℝ → ℂ} {A : Operator ℝ}
variable {P Q : Symbol ℝ}

theorem interval_norm_bound (f : Data ℝ) (hab : a ≤ b) (hC : 0 ≤ C)
    (h : ∀ᵐ z, ‖f z‖ ≤ (Icc a b).indicator (fun _ => C) z) :
    ‖f‖ ≤ √(b-a) * C := by
  have hm : Integrable ((Icc a b).indicator (fun _ => C^2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
  apply (sq_le_sq₀ (norm_nonneg f) (mul_nonneg (sqrt_nonneg _) hC)).mp
  rw [space_sq,mul_pow,sq_sqrt (sub_nonneg.mpr hab)]
  refine le_trans (integral_mono_ae (space_integrable f) hm ?_) ?_
  · filter_upwards [h] with z hz
    by_cases hx : z ∈ Icc a b
    · rw [indicator_of_mem hx] at hz ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) hz _
    · rw [indicator_of_notMem hx] at hz ⊢
      simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using
        pow_le_pow_left₀ (norm_nonneg _) hz 2
  · rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le hab]

theorem radial_row_bound (hab : a ≤ b) (hC : 0 ≤ C)
    (hp : ∀ ξ, P.value ξ ≠ 0 → ξ ∈ Icc a b)
    (hc : Continuous (G x)) (hs : HasCompactSupport (G x))
    (hf : ∀ ξ, P.value ξ ≠ 0 → ‖rowFourier G x ξ‖ ≤ C) (f : Data ℝ) :
    ‖energyAction G (freqOp P f) x‖ ≤ √(b-a)*C*‖f‖ := by
  obtain ⟨v,hv,hx⟩ := row_plancherel hc hs
  rw [hv,← ContinuousLinearMap.adjoint_inner_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [freqOp,P.adjoint_cutoff,← (pl ℝ).norm_map,P.starSymbol.apply_cutoff]
  apply interval_norm_bound _ hab hC
  filter_upwards [hx,P.starSymbol.ae_action (pl ℝ v)] with ξ hξ h₁
  rw [h₁,norm_mul,Symbol.starSymbol,Complex.norm_conj]
  by_cases hh : P.value ξ = 0
  · rw [hh,norm_zero,zero_mul]
    exact indicator_nonneg (fun _ _ => hC) _
  rw [indicator_of_mem (hp ξ hh)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (P.bound ξ)).trans ?_
  rw [← Complex.norm_conj,hξ]
  exact hf ξ hh

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
