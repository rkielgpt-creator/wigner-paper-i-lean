module
public import WalkTruncation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Scale averaging for the planar walk statistic

Section 7 of `research/manuscript/planar/walk.tex` at
ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289, Astra 6.3 bounded-planar researcher.
We derive the moment budget used by `WalkTruncation` from the joint law
of a scale and a signed spectral variable. No independence is required.
The physical spectral measure and the walk moment identity are upstream inputs.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Wigner.Walk

/-- The manuscript averages over positive scales against exp(-t) dt. -/
def scaleLaw : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)))

lemma scaleLaw_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂scaleLaw) = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f t := by
  unfold scaleLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

instance : IsProbabilityMeasure scaleLaw := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have h := scaleLaw_integral (fun _ => 1)
  simpa only [integral_const, Measure.real, smul_eq_mul, mul_one, integral_exp_neg_Ioi_zero] using h

/-- The j-th moment of the actual scale law is j!. -/
theorem scaleLaw_moment (j : ℕ) : (∫ t, t ^ j ∂scaleLaw) = (j.factorial : ℝ) := by
  rw [scaleLaw_integral, ← Real.Gamma_nat_eq_factorial j, Real.Gamma_eq_integral (by positivity)]
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma scaleLaw_integrable_pow (j : ℕ) : Integrable (fun t => t ^ j) scaleLaw := by
  unfold scaleLaw
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, add_sub_cancel_right,
    Real.rpow_natCast, mul_comm, IntegrableOn] using
      Real.GammaIntegral_convergent (show 0 < (j : ℝ) + 1 by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {T X : Ω → ℝ}

/-- Any joint law with the correct marginal in scale and the pointwise spectral
bound yields the even moment estimate and integrability after pushforward. -/
theorem momentBound_of_scale (ht : MeasurePreserving T ν scaleLaw)
    (hx : AEMeasurable X ν) (hdom : ∀ᵐ ω ∂ν, X ω ^ 2 ≤ T ω / 2) :
    MomentBound (ν.map X) := by
  have htInt (j : ℕ) : Integrable (fun ω => T ω ^ j / 2 ^ j) ν :=
    ((ht.integrable_comp (scaleLaw_integrable_pow j).aestronglyMeasurable).mpr
      (scaleLaw_integrable_pow j)).div_const _
  have hle (j : ℕ) : ∀ᵐ ω ∂ν, X ω ^ (2 * j) ≤ T ω ^ j / 2 ^ j := by
    filter_upwards [hdom] with ω hω
    rw [pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hω _
  have hxInt (j : ℕ) : Integrable (fun ω => X ω ^ (2 * j)) ν := by
    refine (htInt j).mono' (by fun_prop) ?_
    filter_upwards [hle j] with ω hω
    rw [Real.norm_of_nonneg (Even.pow_nonneg (even_two_mul j) _)]
    exact hω
  constructor
  · intro j
    rw [integrable_map_measure (by fun_prop) hx]
    exact hxInt j
  · intro j
    rw [integral_map hx (by fun_prop)]
    refine (integral_mono_ae (hxInt j) (htInt j) (hle j)).trans_eq ?_
    rw [integral_div, ← scaleLaw_moment, ← ht.map_eq, integral_map ht.measurable.aemeasurable
      (by fun_prop)]

/-- In particular the explicit odd truncation and strict positivity follow
directly on any such joint probability space with nonnegative mean. -/
theorem scale_truncation [IsProbabilityMeasure ν] (ht : MeasurePreserving T ν scaleLaw)
    (hx : AEMeasurable X ν) (hdom : ∀ᵐ ω ∂ν, X ω ^ 2 ≤ T ω / 2)
    (hm : 0 ≤ ∫ ω, X ω ∂ν) {n : ℕ} (hn : 0 < n) :
    |(∫ ω, Real.exp ((n : ℝ) * X ω) ∂ν) - statistic (ν.map X) n| ≤ 1 / 2 ^ (n ^ 2) ∧
    0 < statistic (ν.map X) n := by
  have h := momentBound_of_scale ht hx hdom
  constructor
  · simpa only [integral_map hx (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp ((n : ℝ) * x)) (ν.map X))] using h.truncation n
  · apply h.statistic_pos hn
    rwa [integral_map hx (by fun_prop)]

#print axioms scaleLaw_moment
#print axioms momentBound_of_scale
#print axioms scale_truncation

end Wigner.Walk
