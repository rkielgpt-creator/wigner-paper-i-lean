module
public import OpposingLowWideGeometry

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low

theorem retained_wide_grid {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ I : Finset ℤ, (∀ i ∈ I, a/2 ≤ dyadic i ∧ dyadic i ≤ 2*b) ∧
      ∀ x : ℝ, a ≤ |x| → |x| ≤ b → ∑ i ∈ I, retainedShell (x/dyadic i) = 1 := by
  have h : 0 < a/2 := by positivity
  obtain ⟨l,hl⟩ := exists_mem_Ico_zpow h (by norm_num : (1:ℝ)<2)
  obtain ⟨u,hu⟩ := exists_mem_Ico_zpow hb (by norm_num : (1:ℝ)<2)
  refine ⟨actualGrid l u,?_,?_⟩
  · intro i hi
    have hi' := actualGrid_bounds (M:=(a/2)⁻¹) (l:=l) (u:=u)
      (by rw [inv_inv]; exact hl.2) hu.1 hi (inv_pos.mpr h)
    rw [inv_mul_eq_div,le_div_iff₀ h,one_mul] at hi'
    exact hi'
  intro x hx hx'
  change ∑ i ∈ actualGrid l u, actualZ (x/dyadic i) = 1
  rw [actualGrid_sum,actualBump_plateau.one]
  change (1:ℝ)-retainedCut (x/dyadic l) = 1
  rw [retained_cut_zero,sub_zero]
  · rw [abs_div,abs_of_pos (dyadic_pos l),le_div_iff₀ (dyadic_pos l)]
    linarith only [show dyadic l ≤ a/2 from hl.1,hx]
  · rw [abs_div,abs_of_pos (dyadic_pos _),div_le_one (dyadic_pos _)]
    exact (hx'.trans hu.2.le).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

def retainedWideBand (e L R l c q K : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedLowWide e L R l c p * retainedShell (p.1/q) * retainedShell ((p.2-2)/(K*q))

theorem retained_wide_band_measurable (e L R l c q K : ℝ) :
    Measurable (retainedWideBand e L R l c q K) := by
  have hm := retained_low_wide_measurable e L R l c
  have hs := retained_shell_smooth.continuous.measurable
  unfold retainedWideBand
  fun_prop

theorem retained_wide_band_range (e L R l c q K : ℝ) (p : ℝ × ℝ) :
    retainedWideBand e L R l c q K p ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := retained_low_wide_range e L R l c p
  obtain ⟨hx,hy⟩ := retained_shell_range (p.1/q)
  obtain ⟨hu,hv⟩ := retained_shell_range ((p.2-2)/(K*q))
  have hh := mul_nonneg ha hx
  exact ⟨mul_nonneg hh hu,(mul_le_of_le_one_right hh hv).trans
    ((mul_le_of_le_one_right ha hy).trans hb)⟩

#print axioms retained_wide_grid
#print axioms retained_wide_band_measurable
#print axioms retained_wide_band_range
end Wigner.Opposing.Tube
