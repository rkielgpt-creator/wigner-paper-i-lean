module
public import OpposingLowWideGrid

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingShell

/-- The two finite index sets are independent. The first coordinate
indexes the scale of time. The second indexes detuning divided by
that time scale. -/
theorem retained_wide_partition {e L R l c δ : ℝ}
    (hR : 0 < R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) :
    ∃ I J : Finset ℤ,
      (∀ i ∈ I, 1/2 ≤ R*dyadic i ∧ dyadic i ≤ 4*l) ∧
      (∀ k ∈ J, c/8 ≤ dyadic k ∧ dyadic k ≤ 8*R) ∧
      ∀ p ∈ retainedQuadrant, absoluteTubeCond e δ p →
        ∑ k ∈ J, ∑ i ∈ I, retainedWideBand e L R l c (dyadic i) (dyadic k) p =
          retainedLowWide e L R l c p := by
  obtain ⟨I,hi,hs⟩ := retained_wide_grid (inv_pos.mpr hR) (show 0 < 2*l by positivity)
  obtain ⟨J,hj,ht⟩ := retained_wide_grid (show 0 < c/4 by positivity) (show 0 < 4*R by positivity)
  have hi' (i) (h : i ∈ I) : 1/2 ≤ R*dyadic i ∧ dyadic i ≤ 4*l := by
    obtain ⟨ha,hb⟩ := hi i h
    have hh := mul_le_mul_of_nonneg_left ha hR.le
    rw [←mul_div_assoc,mul_inv_cancel₀ hR.ne'] at hh
    exact ⟨hh,by linarith⟩
  refine ⟨I,J,hi',fun k h => ?_,?_⟩
  · obtain ⟨ha,hb⟩ := hj k h
    exact ⟨by linarith,by linarith⟩
  intro p hp htube
  by_cases hm : retainedLowWide e L R l c p = 0
  · simp [retainedWideBand,hm]
  obtain ⟨hτ,hu,_⟩ := retained_wide_support hR hl hc hp hm
  obtain ⟨hd,_,hd'⟩ := retained_wide_geometry hR hl hc hsmall hp hm
  have htop : |p.2-2| ≤ 2 := by linarith [Tail.coordinate_small hδ htube]
  have htau := hp.1
  have he := hs p.1 (by rw [abs_of_pos htau]; exact hτ.le) (by rw [abs_of_pos htau]; exact hu.le)
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ I, retainedLowWide e L R l c p * retainedShell (p.1/dyadic i) := by
      apply Finset.sum_congr rfl
      intro i hii
      have hq := dyadic_pos i
      by_cases hne : retainedShell (p.1/dyadic i) = 0
      · simp [retainedWideBand,hne]
      have hz := (retained_shell_support _ hne).1
      rw [abs_of_pos (div_pos htau hq),le_div_iff₀ hq] at hz
      have h₁ : c/4 ≤ |(p.2-2)/dyadic i| := by
        rw [abs_div,abs_of_pos hq,le_div_iff₀ hq]
        linarith only [hd,mul_le_mul_of_nonneg_left hz hc.le]
      have h₂ : |(p.2-2)/dyadic i| ≤ 4*R := by
        rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]
        linarith only [htop,(hi' i hii).1]
      have he' (k : ℤ) : (p.2-2)/(dyadic k*dyadic i) = (p.2-2)/dyadic i/dyadic k := by
        rw [div_div,mul_comm]
      simp only [retainedWideBand,he',←Finset.mul_sum,ht _ h₁ h₂,mul_one]
    _ = _ := by rw [← Finset.mul_sum,he,mul_one]

#print axioms retained_wide_partition
end Wigner.Opposing.Tube
