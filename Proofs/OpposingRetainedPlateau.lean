module
public import OpposingRetainedWindow

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal

theorem retained_detuning_plateau {e L R : ℝ} {n N K : ℕ} {p : ℝ × ℝ}
    (hL : 4*Real.sqrt (shearB e) ≤ L) (hR : 1 ≤ R)
    (hs : RetainedScales n R N K) (hτ : 0 < p.1) (ht : 0 < p.2)
    (hγ : |gamma (shearB e) p.1 p.2| ≤ 1) :
    retainedCore e L R p + (1-retainedCore e L R p)*retainedDetuning e K p = 1 := by
  have hb : 1 ≤ shearB e := by unfold shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hR0 := zero_lt_one.trans_le hR
  by_cases hc : retainedCore e L R p = 1
  · rw [hc,sub_self,zero_mul,add_zero]
  have hd : 1 < |(p.2-center (shearB e) p.1)/(L*(1/R))| :=
    lt_of_not_ge (fun h => hc (retained_cut_one _ h))
  rw [abs_div,abs_of_pos (by positivity : 0 < L*(1/R)),lt_div_iff₀ (by positivity),
    one_mul] at hd
  have he := retained_detuning_upper hb hτ ht
  have hg : 1/R < |gamma (shearB e) p.1 p.2| :=
    lt_of_mul_lt_mul_left (hd.trans_le (he.trans
      (mul_le_mul_of_nonneg_right hL (abs_nonneg _)))) hL0.le
  rw [div_lt_iff₀ hR0,mul_comm] at hg
  have hk : 2 ≤ |unequalQ K * gamma (shearB e) p.1 p.2| := by
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (unequalQ_one_le K))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.detune (abs_nonneg _))
    linarith
  rw [retainedDetuning,retained_detuning_telescope,retained_cut_one _ hγ,
    retained_cut_zero _ hk]
  ring

/-- The low, detuning-core and retained masks cover exactly one on
the critical region. -/
theorem retained_window_plateau {e L R l : ℝ} {n N K : ℕ} {p : ℝ × ℝ}
    (hL : 4*Real.sqrt (shearB e) ≤ L) (hR : 1 ≤ R) (hl : 0 < l)
    (hs : RetainedScales n R N K) (hp : p ∈ criticalRegion e R (1/2) l) :
    retainedWindow e L R l N K p = 1 := by
  obtain ⟨hτ,ht,hβ,hγ⟩ := (criticalRegion_mem _ _ _ _ _).mp hp
  have hR0 := zero_lt_one.trans_le hR
  have hτ0 := lt_trans (by positivity) hτ
  have hw : retainedTime R p.1 = 1 := by
    have hu : 2 ≤ |p.1/(1/R)| := by
      rw [abs_of_pos (by positivity),le_div_iff₀ (by positivity),one_div]
      exact hτ.le
    rw [retainedTime,retained_cut_zero _ hu,sub_zero]
  have hq0 := zero_lt_one.trans_le (unequalQ_one_le N)
  have hu : retainedCut (p.1/unequalQ N) = 1 := by
    apply retained_cut_one
    rw [abs_div,abs_of_pos hq0,div_le_one hq0]
    linarith only [hβ,hs.upper]
  unfold retainedWindow retainedLow retainedNear retainedFar retainedIntermediate
  rw [hw,hu]
  by_cases h : p.1 ≤ l
  · have ha : |p.1/l| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one hl]; exact h
    rw [retained_cut_one _ ha]
    ring
  · have hγ' : |gamma (shearB e) p.1 p.2| ≤ 1 := by
      rw [abs_of_pos hτ0] at hγ
      exact le_of_mul_le_mul_left (by rw [mul_one]; exact hγ.le.trans (le_of_not_ge h)) hτ0
    have hD := retained_detuning_plateau hL hR hs hτ0 ht hγ'
    linear_combination (1-retainedCut (p.1/l))*hD

def retainedBandMask (e L R : ℝ) (χz : ℝ → ℝ) (q : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  χz (p.1/q) * retainedShell (gamma (shearB e) p.1 p.2/unequalEta k) *
    retainedTime R p.1 * (1-retainedCore e L R p)

/-- Exact finite expansion using the same angular and detuning
cutoffs as the Cartesian row estimates. -/
theorem retained_far_partition {n N : ℕ} (hn : n ≤ N) (K : ℕ) (e L R l : ℝ) (p : ℝ × ℝ) :
    retainedFar e L R l N K p =
      (∑ k ∈ Finset.range K, retainedBandMask e L R (retainedIntermediate l n) 1 k p) +
      (∑ m ∈ Finset.Ioc n N, ∑ k ∈ Finset.range K,
        retainedBandMask e L R retainedShell (unequalQ m) k p) := by
  unfold retainedFar retainedDetuning retainedBandMask
  rw [← retained_frequency_telescope hn]
  simp only [div_one,← Finset.sum_mul,← Finset.mul_sum]
  ring

#print axioms retained_detuning_plateau
#print axioms retained_window_plateau
#print axioms retained_far_partition
end Wigner.Opposing.Tube
