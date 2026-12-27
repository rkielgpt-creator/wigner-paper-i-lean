module
public import WalkSeries

@[expose] public section

/-!
# The exponential rate in the dilation variable

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 52-56 and 119-121 at 0825c02a. The body here is already
normalized. The integer argument is for the full exponential series.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology Wigner.Strip.Interior

variable {K : Set ℂ}

def dilateSpectra (hk : IsCompact K) : Set ℝ :=
  {s | ∃ b : ℝ, 0 < b ∧ s ∈ spectrum ℝ (localization one_pos (scaled_compact hk b))}

theorem allSpectra_eq (hk : IsCompact K) : allSpectra hk = dilateSpectra hk := by
  ext s
  constructor
  · rintro ⟨t,ht,hst⟩
    refine ⟨√t,sqrt_pos.mpr ht,?_⟩
    rw [spectrum_scale (sqrt_pos.mpr ht) one_pos]
    simpa only [one_div, sq_sqrt ht.le] using hst
  · rintro ⟨b,hb,hsb⟩
    rw [spectrum_scale hb one_pos] at hsb
    exact ⟨b^2, sq_pos_of_pos hb, by simpa only [one_div] using hsb⟩

theorem walkSeries_rate (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : BddAbove (dilateSpectra hk)) :
    Tendsto (fun n : ℕ => log (∑' k : ℕ, (n : ℝ)^k * walkCoeff K k) / n)
      atTop (𝓝 (sSup (dilateSpectra hk))) := by
  rw [← allSpectra_eq] at hs ⊢
  simp_rw [(expAverage_series hk hK (Nat.cast_nonneg _)).tsum_eq]
  exact (expAverage_growth hk hK hne hs).comp tendsto_natCast_atTop_atTop

theorem walkSeries_rate_unbounded (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) (hs : ¬ BddAbove (dilateSpectra hk)) :
    Tendsto (fun n : ℕ => log (∑' k : ℕ, (n : ℝ)^k * walkCoeff K k) / n)
      atTop atTop := by
  rw [← allSpectra_eq] at hs
  simp_rw [(expAverage_series hk hK (Nat.cast_nonneg _)).tsum_eq]
  exact (expAverage_unbounded hk hK hne hs).comp tendsto_natCast_atTop_atTop

#print axioms allSpectra_eq
#print axioms walkSeries_rate
#print axioms walkSeries_rate_unbounded
end Wigner.Walk
