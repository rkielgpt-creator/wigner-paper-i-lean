module
public import WalkLaw

@[expose] public section

/-!
# The physical walk moment identity
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 51-81 at cb87dfbe. The set is already normalized
to area π. The center is an independent uniform point of the same set.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real

private lemma power_kernel {t : ℝ} (ht : 0 < t) {K : Set ℂ}
    (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π) (k : ℕ) (c : ℂ) :
    let hh := inv_pos.mpr ht
    inner ℂ (probe hh c) ((localization hh hk ^ k) (probe hh c)) =
      ∫ zs, (t:ℂ)^k * Complex.exp
        (-phase (endpointSq c (List.ofFn zs)) (area (steps c (List.ofFn zs))) * t)
        ∂samples (uniformPoint K) k := by
  intro hh
  rw [localization_power hh hk hK]
  simp_rw [ordered_overlap hh, Complex.ofReal_inv, inv_inv, div_inv_eq_mul, integral_const_mul]

def walkExp (k : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℂ :=
  (t:ℂ)^k * Complex.exp (-phase z.1 z.2 * t)

theorem walkExp_integrable {t : ℝ} (ht : 0 < t) {K : Set ℂ}
    (hK : volume K = ENNReal.ofReal π) (k : ℕ) :
    Integrable (fun p => walkExp k t (geometry k p)) (jointPoints K k) := by
  let _ := uniformPoint_prob hK
  unfold jointPoints
  have hc : Continuous (walkExp k t) := by unfold walkExp phase; fun_prop
  apply Integrable.of_bound (hc.comp (continuous_geometry k)).aestronglyMeasurable (t^k)
  refine ae_of_all _ fun p => ?_
  rw [Function.comp_apply, walkExp, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Complex.norm_exp]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.mul_re, Complex.neg_re, phase_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (endpointSq_nonneg _ _)) ht.le

theorem walk_moment {K : Set ℂ} (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    let hh := inv_pos.mpr ht
    (∫ c, inner ℂ (probe hh c) ((localization hh hk ^ k) (probe hh c)) ∂uniformPoint K) =
      ∫ z, walkExp k t z ∂walkLaw K k := by
  intro hh
  let _ := uniformPoint_prob hK
  have hc : Continuous (walkExp k t) := by unfold walkExp phase; fun_prop
  rw [walkLaw, integral_map (continuous_geometry k).measurable.aemeasurable hc.aestronglyMeasurable,
    jointPoints, integral_prod _ (walkExp_integrable ht hK k)]
  exact integral_congr_ae (ae_of_all _ fun c => power_kernel ht hk hK k c)

theorem walk_moment_re {K : Set ℂ} (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    let hh := inv_pos.mpr ht
    (∫ c, inner ℂ (probe hh c) ((localization hh hk ^ k) (probe hh c)) ∂uniformPoint K).re =
      ∫ z, walkKernel k z.1 z.2 t ∂walkLaw K k := by
  intro hh
  rw [walk_moment hk hK ht k]
  have hc : Continuous (walkExp k t) := by unfold walkExp phase; fun_prop
  have hi : Integrable (walkExp k t) (walkLaw K k) :=
    (integrable_map_measure hc.aestronglyMeasurable
      (continuous_geometry k).measurable.aemeasurable).mpr (walkExp_integrable ht hK k)
  exact (integral_re hi).symm

/-- The extension to nonpositive scales is immaterial for the exponential law. -/
def probeMoment {K : Set ℂ} (hk : IsCompact K) (k : ℕ) (t : ℝ) : ℝ :=
  if ht : 0 < t then
    let hh := inv_pos.mpr ht
    (∫ c, inner ℂ (probe hh c) ((localization hh hk ^ k) (probe hh c)) ∂uniformPoint K).re
  else 0

theorem probeMoment_ae {K : Set ℂ} (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (k : ℕ) : probeMoment hk k =ᵐ[scaleLaw]
      fun t => ∫ z, walkKernel k z.1 z.2 t ∂walkLaw K k := by
  have hs : ∀ᵐ t ∂scaleLaw, 0 < t := by
    unfold scaleLaw
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hs] with t ht
  rw [probeMoment, dite_eq_left ht]
  exact walk_moment_re hk hK ht k

theorem probeMoment_integrable {K : Set ℂ} (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) (k : ℕ) :
    Integrable (probeMoment hk k) scaleLaw := by
  let _ := walkLaw_prob hK k
  have hm : StronglyMeasurable (fun p : ℝ × ℝ × ℝ => walkKernel k p.2.1 p.2.2 p.1) := by
    unfold walkKernel phase
    fun_prop
  apply (scaleLaw_integrable_pow k).norm.mono'
  · exact (hm.integral_prod_right' (ν := walkLaw K k)).aestronglyMeasurable.congr
      (probeMoment_ae hk hK k).symm
  filter_upwards [probeMoment_ae hk hK k] with t ht
  by_cases hp : 0 < t
  · rw [ht]
    refine (norm_integral_le_of_norm_le_const (C := ‖t ^ k‖) ?_).trans (by simp)
    filter_upwards [walkLaw_pos K k] with z hz
    rw [Real.norm_eq_abs, walkKernel]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, norm_pow, Complex.norm_exp]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff, Complex.re_mul_ofReal, Complex.neg_re, phase_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hp.le
  · simp [probeMoment, hp]

/-- Equation bp:walkintegral with the physical localization and uniform points. -/
theorem walk_integral {K : Set ℂ} (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (k : ℕ) :
    (∫ t, probeMoment hk k t ∂scaleLaw) / k.factorial =
      ∫ z, walkValue k z.1 z.2 ∂walkLaw K k := by
  let _ := walkLaw_prob hK k
  rw [integral_congr_ae (probeMoment_ae hk hK k)]
  exact averaged_walk k measurable_fst measurable_snd (walkLaw_pos K k)

#print axioms walk_moment
#print axioms walk_moment_re
#print axioms probeMoment_integrable
#print axioms walk_integral
end Wigner.Walk
