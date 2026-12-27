module
public import OpposingLowActualGrid

@[expose] public section

/-! Central deletion makes the lower dyadic endpoint vanish exactly.
No short-time error remains in this part of the partition. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff
open scoped ContDiff
variable {e M a c L c₀ τ₀ : ℝ} {ψ : ℝ → ℝ} {l u : ℤ}

def actualLow (e M a c L c₀ : ℝ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((smoothWindow e M a c p * actualFactors e M L c₀ ψ p : ℝ):ℂ)
  else 0

theorem actualFactors_lower (hM : 0 < M) (hc : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hL : 16*shearB e ≤ L) (p : ℝ × ℝ) (hτ : 0 < p.1)
    (hp : actualFactors e M L c₀ ψ p ≠ 0) : 2*M⁻¹ < p.1 := by
  have hb : 1 ≤ shearB e := le_add_of_nonneg_right (by positivity : 0 ≤ e^2/4)
  have hl : 4 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hn : 1 < |tubeCoordinate e p/(L*(1/M))| := by
    by_contra! h
    apply hp
    rw [actualFactors,actualBump_plateau.one _ h,sub_self,zero_mul,zero_mul]
  have hu : |tubeCoordinate e p/(c₀*p.1)| ≤ 2 := by
    by_contra! h
    apply hp
    simp [actualFactors,actualBump_plateau.zero _ h]
  rw [abs_div,abs_of_pos (by positivity : 0 < L*(1/M)),lt_div_iff₀ (by positivity),
    one_mul,one_div] at hn
  rw [abs_div,abs_of_pos (by positivity : 0 < c₀*p.1),div_le_iff₀ (by positivity)] at hu
  nlinarith [mul_le_of_le_one_left hτ.le hc₁,mul_le_mul_of_nonneg_right hl (inv_pos.mpr hM).le]

theorem actualLow_sum (hM : 0 < M) (hc : 0 < c₀) (hc₁ : c₀ ≤ 1) (hL : 16*shearB e ≤ L)
    (hψ : ∀ x, τ₀ < x → ψ x = 0) (hl : dyadic l ≤ M⁻¹) (hu : τ₀ < dyadic (u+1))
    (p : ℝ × ℝ) : ∑ i ∈ actualGrid l u, actualShell e M a c L c₀ ψ (dyadic i) p =
      actualLow e M a c L c₀ ψ p := by
  by_cases hpos : 0 < p.1 ∧ 0 < p.2
  swap
  · simp [actualShell,actualLow,hpos]
  by_cases hzero : actualFactors e M L c₀ ψ p = 0
  · simp [actualShell,actualLow,hpos,hzero]
  have ht := actualFactors_lower hM hc hc₁ hL p hpos.1 hzero
  have hτ : p.1 ≤ τ₀ := by
    by_contra! h
    exact hzero (by simp [actualFactors,hψ _ h])
  have hh : 2 < |p.1/dyadic l| := by
    rw [abs_of_pos (div_pos hpos.1 (dyadic_pos l)),lt_div_iff₀ (dyadic_pos l)]
    linarith
  have he := actualGrid_covered hu l hpos.1 hτ
  rw [actualBump_plateau.zero _ hh,sub_zero] at he
  simp only [actualShell,actualLow,ite_eq_left hpos,Complex.ofReal_mul,
    ← Finset.mul_sum,← Complex.ofReal_sum,he,Complex.ofReal_one,mul_one]

theorem actualLow_grid (hM : 0 < M) (hτ₀ : 0 < τ₀) (hc : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hL : 16*shearB e ≤ L) (hψ : ∀ x, τ₀ < x → ψ x = 0) :
    ∃ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 2*τ₀) ∧
      ∀ p, ∑ i ∈ I, actualShell e M a c L c₀ ψ (dyadic i) p = actualLow e M a c L c₀ ψ p := by
  obtain ⟨l,hl⟩ := exists_mem_Ico_zpow (inv_pos.mpr hM) (by norm_num : (1:ℝ)<2)
  obtain ⟨u,hu⟩ := exists_mem_Ico_zpow hτ₀ (by norm_num : (1:ℝ)<2)
  exact ⟨actualGrid l u,fun _ hi => actualGrid_bounds hl.2 hu.1 hi hM,
    actualLow_sum hM hc hc₁ hL hψ hl.1 hu.2⟩

end Flandrin.OpposingTemporal.Stationary.Low
