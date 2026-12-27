module
public import WalkTail
public import WalkRates

@[expose] public section

/-!
# The logarithmic limit and eventual failure on the physical walk law
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 135-145 at bbef314e. The positive truncated average and
the full average differ by at most a factor of two for n ≥ 1.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology

variable {K : Set ℂ}

private lemma log_sandwich (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    {n : ℕ} (hn : 0 < n) :
    log (expAverage hk n) / n - log 2 / n ≤ log (geometricTest (walkLaw K) n) / n ∧
    log (geometricTest (walkLaw K) n) / n ≤ log (expAverage hk n) / n + log 2 / n := by
  have h := walk_sandwich hk hK hn
  have hf := zero_lt_one.trans_le (one_le_expAverage hk hK (Nat.cast_nonneg n))
  rw [← sub_div, ← add_div, ← log_div hf.ne' (by norm_num), ← log_mul hf.ne' (by norm_num)]
  exact ⟨div_le_div_of_nonneg_right (Real.log_le_log (half_pos hf) h.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Real.log_le_log (walkTest_pos hk hK hn) h.2) (Nat.cast_nonneg _)⟩

private lemma log_two_limit : Tendsto (fun n : ℕ => log 2 / n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem walkTest_limit (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : BddAbove (dilateSpectra hk)) :
    Tendsto (fun n : ℕ => log (geometricTest (walkLaw K) n) / n) atTop
      (𝓝 (sSup (dilateSpectra hk))) := by
  rw [← allSpectra_eq] at hs ⊢
  have hf : Tendsto (fun n : ℕ => log (expAverage hk n) / n) atTop
      (𝓝 (sSup (allSpectra hk))) :=
    (expAverage_growth hk hK hne hs).comp tendsto_natCast_atTop_atTop
  have lo := hf.sub log_two_limit
  have hi := hf.add log_two_limit
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using (log_sandwich hk hK hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (log_sandwich hk hK hn).2

theorem walkTest_unbounded (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : ¬ BddAbove (dilateSpectra hk)) :
    Tendsto (fun n : ℕ => log (geometricTest (walkLaw K) n) / n) atTop atTop := by
  rw [← allSpectra_eq] at hs
  have hf : Tendsto (fun n : ℕ => log (expAverage hk n) / n) atTop atTop :=
    (expAverage_unbounded hk hK hne hs).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop 0, hf.eventually (eventually_ge_atTop (b+1)),
    log_two_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn hn' hs'
  refine le_trans ?_ (log_sandwich hk hK hn).1
  linarith

theorem walkTest_failure (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) {b : ℝ} (hb : ∃ s ∈ dilateSpectra hk, b < s) :
    ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < geometricTest (walkLaw K) n := by
  obtain ⟨s,hs,hbs⟩ := hb
  have hl : ∀ᶠ n : ℕ in atTop, b < log (geometricTest (walkLaw K) n) / n := by
    by_cases h : BddAbove (dilateSpectra hk)
    · exact (walkTest_limit hk hK hne h).eventually (lt_mem_nhds (hbs.trans_le (le_csSup h hs)))
    · exact (walkTest_unbounded hk hK hne h).eventually (eventually_gt_atTop b)
  filter_upwards [hl, eventually_gt_atTop 0] with n h hn
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm] at h
  exact (odd_le_exp _ _).trans_lt ((Real.lt_log_iff_exp_lt (walkTest_pos hk hK hn)).mp h)

#print axioms walkTest_limit
#print axioms walkTest_unbounded
#print axioms walkTest_failure
end Wigner.Walk
