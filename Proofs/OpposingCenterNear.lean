module
public import OpposingCenterCap
public import OpposingRetainedRemainder

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.InverseCutoff Flandrin.OpposingGlobal Flandrin.OpposingCenter.Pure
open scoped Real

theorem retained_near_support {e L R l : ℝ} {N : ℕ} {p : ℝ × ℝ}
    (hL : 0 < L) (hR : 1 ≤ R) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hp : p ∈ retainedQuadrant) (hn : retainedNear e L R l N p ≠ 0) :
    p ∈ strip (shearB e) R⁻¹ (2*L) R⁻¹ (2^(N+1)) := by
  have hr := zero_lt_one.trans_le hR
  have ht := hp.1
  obtain ⟨h0,hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨htm,hm⟩ := mul_ne_zero_iff.mp h0
  have hlower : R⁻¹ ≤ p.1 := by
    by_contra! hx
    have he : |p.1 / (1/R)| ≤ 1 := by
      rw [abs_of_pos (by positivity),one_div]
      exact (div_le_one (by positivity)).mpr hx.le
    exact htm (sub_eq_zero.mpr (retained_cut_one _ he).symm)
  have hu := (retained_intermediate_support hl hl' N ht hm).2
  have hd : |(p.2-center (shearB e) p.1)/(L*(1/R))| < 2 :=
    lt_of_not_ge fun hx => hc (retained_cut_zero _ hx)
  refine ⟨⟨hlower,by rw [pow_succ']; exact hu⟩,abs_le.mp ?_⟩
  rw [one_div,mul_comm L,← div_div] at hd
  rw [abs_div,abs_of_pos hL] at hd
  exact ((div_lt_iff₀ hL).mp hd).le

/-- Uniform estimate for the complete center term of the retained partition. -/
theorem retained_near_uniform {e L : ℝ} (he : 0 < e) (hL : 0 < L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {l R δ : ℝ} {N j : ℕ} {χ : ℝ → ℝ},
    ∀ hR : 1 ≤ R, 0 < l → l ≤ 1/2 → δ ≤ 1/(16*shearB e) → j ≤ 2 →
    Continuous χ → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, δ < |x| → χ x = 0) →
    ‖retainedIntegral (retainedAction e R hR j χ) (retainedNear e L R l N)‖ ≤ M := by
  obtain ⟨M,hM,hs⟩ := physical_center_cap he (show 0 ≤ 2*L by positivity)
  refine ⟨M,hM,?_⟩
  intro l R δ N j χ hR hl hl' hδ hj hχ hb hz
  have hr := zero_lt_one.trans_le hR
  let A := retainedAction e R hR j χ
  let S := strip (shearB e) R⁻¹ (2*L) R⁻¹ (2^(N+1))
  let m := retainedQuadrant.indicator (fun p => (retainedNear e L R l N p : ℂ))
  have hQ : MeasurableSet retainedQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hm : Measurable m := (Complex.continuous_ofReal.measurable.comp
    (retained_window_measurable e L R l N 0).2.1).indicator hQ
  have hmb (p : ℝ × ℝ) : ‖m p‖ ≤ 1 := by
    unfold m
    by_cases hp : p ∈ retainedQuadrant
    · obtain ⟨hu,hv⟩ := (retained_window_range hl hl' e L R N 0 p).2.1
      rw [indicator_of_mem hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
      exact hv
    · rw [indicator_of_notMem hp,norm_zero]; exact zero_le_one
  have heq : S.indicator (fun p => m p • A p) =
      retainedQuadrant.indicator (retainedMasked A (retainedNear e L R l N)) := by
    ext1 p
    by_cases hp : p ∈ retainedQuadrant
    · rw [indicator_of_mem hp]
      by_cases ht : p ∈ S
      · rw [indicator_of_mem ht]; unfold m; rw [indicator_of_mem hp]; rfl
      · have hz' : retainedNear e L R l N p = 0 :=
          by_contra fun hne => ht (retained_near_support hL hR hl hl' hp hne)
        rw [indicator_of_notMem ht,retainedMasked,hz',Complex.ofReal_zero]
        exact (zero_smul ℂ (A p)).symm
    · rw [indicator_of_notMem hp]
      by_cases ht : p ∈ S
      · rw [indicator_of_mem ht]; unfold m; rw [indicator_of_notMem hp]; exact zero_smul ℂ (A p)
      · rw [indicator_of_notMem ht]
  change ‖∫ p in retainedQuadrant, retainedMasked A (retainedNear e L R l N) p‖ ≤ M
  rw [← integral_indicator hQ,← heq,integral_indicator (strip_measurable _ _ _ _ _)]
  exact hs (inv_pos.mpr hr) (inv_le_one_of_one_le₀ hR) (inv_mul_cancel₀ hr.ne')
    hδ hj hχ hb hz m hm hmb (N+1)

#print axioms retained_near_support
#print axioms retained_near_uniform
end Wigner.Opposing.Tube
