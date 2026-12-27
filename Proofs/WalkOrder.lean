module
public import WalkRates
public import WalkCriterion

@[expose] public section

/-!
# Spectral upper bounds imply the physical walk tests

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 139-143 at bbef314e. We use the real continuous functional
calculus at each scale, then average the finite sum over centers and scales.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Finset Wigner.Strip.Interior

/-- The odd Taylor comparison holds on every unit vector, including when
the operator has negative spectrum. -/
theorem taylor_vector_upper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {b : ℝ} (hb : ∀ s ∈ spectrum ℝ A, s ≤ b) {f : H} (hf : ‖f‖ = 1) (n : ℕ) :
    ∑ k ∈ range (2*n^2+2), ((n : ℝ)^k / k.factorial) * (inner ℂ f ((A^k) f)).re ≤
      taylor (2*n^2+1) (n*b) := by
  let p (k : ℕ) (s : ℝ) := ((n : ℝ)^k / k.factorial) * s^k
  have hp (k : ℕ) : ContinuousOn (p k) (spectrum ℝ A) := by unfold p; fun_prop
  have he (s : ℝ) : (∑ k ∈ range (2*n^2+2), p k) s = taylor (2*n^2+1) (n*s) := by
    simp only [Finset.sum_apply, p, div_mul_eq_mul_div, taylor, mul_pow]
  have hc (k : ℕ) : cfc (p k) A = ((n : ℝ)^k / k.factorial) • A^k := by
    rw [show p k = fun s : ℝ => ((n : ℝ)^k / k.factorial) * s^k from rfl,
      cfc_const_mul _ (fun s : ℝ => s^k) A (by fun_prop), cfc_pow_id A k ha]
  have h : cfc (∑ k ∈ range (2*n^2+2), p k) A ≤
      algebraMap ℝ (H →L[ℂ] H) (taylor (2*n^2+1) (n*b)) := by
    apply cfc_le_algebraMap _ _ A _ _ ha
    · intro s hs
      rw [he]
      exact (odd_strictMono (n^2)).monotone
        (mul_le_mul_of_nonneg_left (hb s hs) (Nat.cast_nonneg _))
    · rw [show (∑ k ∈ range (2*n^2+2), p k) =
          fun s => ∑ k ∈ range (2*n^2+2), p k s from funext fun _ => Finset.sum_apply ..]
      exact continuousOn_finsetSum _ (fun k _ => hp k)
  rw [cfc_sum p A _ (fun k _ => hp k)] at h
  simp_rw [hc] at h
  have hi := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right f
  rw [RCLike.re_to_complex, sub_apply, ContinuousLinearMap.algebraMap_apply, sum_apply,
    inner_sub_right,
    inner_sum, Complex.sub_re, Complex.re_sum, sub_nonneg] at hi
  simpa only [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, hf, one_pow, RCLike.ofReal_one, Complex.ofReal_re, mul_one] using hi

private lemma sum_average_upper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (a : ℕ → ℝ) {f : ℕ → α → ℝ} (hi : ∀ k, Integrable (f k) μ)
    {g : α → ℝ} (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ∑ k ∈ s, a k * f k x ≤ g x) :
    ∑ k ∈ s, a k * (∫ x, f k x ∂μ) ≤ ∫ x, g x ∂μ := by
  have hint : ∀ k ∈ s, Integrable (fun x => a k * f k x) μ := fun k _ => (hi k).const_mul _
  have hle := integral_mono_ae (integrable_finsetSum s hint) hg h
  rw [integral_finsetSum s hint] at hle
  simpa only [integral_const_mul] using hle

variable {K : Set ℂ}

/-- The spectral bound may depend on scale. This retains strict gains on
sets of positive scale measure. -/
theorem walkTest_scale_upper (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (u : ℝ → ℝ) (hu : ∀ t (ht : 0 < t),
      ∀ s ∈ spectrum ℝ (localization (inv_pos.mpr ht) hk), s ≤ u t)
    (n : ℕ) (hi : Integrable (fun t => taylor (2*n^2+1) (n*u t)) scaleLaw) :
    geometricTest (walkLaw K) n ≤ ∫ t, taylor (2*n^2+1) (n*u t) ∂scaleLaw := by
  let _ := uniformPoint_prob hK
  have hs : ∀ᵐ t ∂scaleLaw, 0 < t := by
    unfold scaleLaw
    exact (ae_restrict_mem measurableSet_Ioi).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  unfold geometricTest
  simp_rw [← walk_integral hk hK, ← mul_div_assoc, ← div_mul_eq_mul_div]
  apply sum_average_upper _ _ (probeMoment_integrable hk hK) hi
  filter_upwards [hs] with t ht
  simp_rw [← center_power hk hK ht]
  have he : (∫ _z, taylor (2*n^2+1) (n*u t) ∂uniformPoint K) =
      taylor (2*n^2+1) (n*u t) := by simp
  refine le_trans (sum_average_upper _ _ (center_power_integrable hk hK ht)
    (integrable_const _) ?_) he.le
  filter_upwards with z
  exact taylor_vector_upper (localization_selfAdjoint hk _) (hu t ht) (unit_probe _ z) n

/-- A common spectral cap at all positive scales gives every finite walk test. -/
theorem walkTest_upper (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {b : ℝ} (hb : ∀ s ∈ allSpectra hk, s ≤ b) (n : ℕ) :
    geometricTest (walkLaw K) n ≤ taylor (2*n^2+1) (n*b) := by
  simpa using walkTest_scale_upper hk hK (fun _ => b)
    (fun t ht s h => hb s ⟨t, ht, h⟩) n (integrable_const _)

#print axioms taylor_vector_upper
#print axioms walkTest_scale_upper
#print axioms walkTest_upper

end Wigner.Walk
