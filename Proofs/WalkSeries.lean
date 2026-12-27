module
public import WalkCenter
public import WalkExpVector
public import WalkTangent

@[expose] public section

/-!
# The physical exponential average has the walk coefficients

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 82-92 at 0825c02a. We pass through the center and
the scale separately using the same exponential majorant.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ}

private theorem scalar_exp (y : ℝ) :
    HasSum (fun k : ℕ => y^k / k.factorial) (exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private lemma positive_scale : ∀ᵐ t ∂scaleLaw, 0 < t := by
  unfold scaleLaw
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

def walkCoeff (K : Set ℂ) (k : ℕ) :=
  ∫ z, walkValue k z.1 z.2 ∂walkLaw K k

theorem center_exp_series (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasSum (fun k : ℕ => (x^k / k.factorial) * probeMoment hk k t)
      (∫ z, expResponse hk x (t,z) ∂uniformPoint K) := by
  let _ := uniformPoint_prob hK
  let hh := inv_pos.mpr ht
  let A := localization hh hk
  let f (k : ℕ) (z : ℂ) :=
    (x^k / k.factorial) * (inner ℂ (probe hh z) ((A^k) (probe hh z))).re
  have he (k : ℕ) : (x^k / k.factorial) * probeMoment hk k t =
      ∫ z, f k z ∂uniformPoint K := by
    rw [← center_power hk hK ht k, ← integral_const_mul]
  simp_rw [he]
  refine hasSum_integral_of_dominated_convergence
    (fun k _ => (x*√(t/2))^k / k.factorial) ?_ ?_ ?_ ?_ ?_
  · exact fun k => ((center_power_integrable hk hK ht k).const_mul _).aestronglyMeasurable
  · exact fun k => ae_of_all _ fun z => exp_vector_bound hx (unit_probe hh z) (walk_norm ht hk hK) k
  · exact ae_of_all _ fun _ => (scalar_exp _).summable
  · exact integrable_const _
  · filter_upwards with z
    rw [expResponse_at hk x ht]
    exact exp_vector_series A (probe hh z) x

theorem expAverage_series (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k => x^k * walkCoeff K k) (expAverage hk x) := by
  let _ := uniformPoint_prob hK
  have he (k : ℕ) : x^k * walkCoeff K k =
      ∫ t, (x^k / k.factorial) * probeMoment hk k t ∂scaleLaw := by
    rw [walkCoeff, ← walk_integral hk hK, integral_const_mul]
    ring
  rw [expAverage_eq hk hK hx]
  simp_rw [he]
  refine hasSum_integral_of_dominated_convergence
    (F := fun k t => (x^k / k.factorial) * probeMoment hk k t)
    (fun k t => (x*√(t/2))^k / k.factorial) ?_ ?_ ?_ ?_ ?_
  · exact fun k => ((probeMoment_integrable hk hK k).const_mul _).aestronglyMeasurable
  · intro k
    filter_upwards [positive_scale] with t ht
    rw [← center_power hk hK ht, ← integral_const_mul]
    exact (norm_integral_le_of_norm_le_const (C := (x*√(t/2))^k / k.factorial)
      (ae_of_all _ fun z => exp_vector_bound hx (unit_probe _ z) (walk_norm ht hk hK) k)).trans
        (by simp)
  · exact ae_of_all _ fun _ => (scalar_exp _).summable
  · simp_rw [(scalar_exp _).tsum_eq]
    exact scaleLaw_exp_sqrt_integrable x
  · exact positive_scale.mono fun _ ht => center_exp_series hk hK hx ht

theorem expAverage_tangent (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x : ℝ} (hx : 0 ≤ x) : 1 + x * walkCoeff K 1 ≤ expAverage hk x := by
  let _ := uniformPoint_prob hK
  have hi := expResponse_integrable hk hK hx
  have he : walkCoeff K 1 = ∫ t, probeMoment hk 1 t ∂scaleLaw := by
    rw [walkCoeff, ← walk_integral hk hK]
    simp
  rw [he, expAverage_eq hk hK hx]
  have hlin {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
      {f : α → ℝ} (hf : Integrable f μ) :
      1 + x * (∫ z, f z ∂μ) = ∫ z, 1 + x * f z ∂μ := by
    rw [integral_add (integrable_const _) (hf.const_mul _), integral_const_mul]
    simp
  rw [hlin (probeMoment_integrable hk hK 1)]
  apply integral_mono_ae ((integrable_const _).add
    ((probeMoment_integrable hk hK 1).const_mul _)) hi.integral_prod_left
  filter_upwards [positive_scale, hi.prod_right_ae] with t ht hit
  rw [Pi.add_apply, ← center_power hk hK ht, hlin (center_power_integrable hk hK ht 1)]
  apply integral_mono_ae ((integrable_const _).add
    ((center_power_integrable hk hK ht 1).const_mul _)) hit
  filter_upwards with z
  rw [Pi.add_apply, expResponse_at hk x ht, pow_one]
  exact exp_vector_tangent (localization_selfAdjoint hk _) (unit_probe _ z) x

theorem one_le_expAverage (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {x : ℝ} (hx : 0 ≤ x) : 1 ≤ expAverage hk x :=
  (le_add_of_nonneg_right (mul_nonneg hx (first_coefficient_pos hK).le)).trans
    (expAverage_tangent hk hK hx)

#print axioms center_exp_series
#print axioms expAverage_series
#print axioms expAverage_tangent
#print axioms one_le_expAverage
end Wigner.Walk
