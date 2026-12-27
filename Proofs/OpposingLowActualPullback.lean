module
public import OpposingLowActualMask

@[expose] public section

/-! Exact compatibility of the smooth global window with both central
deletions in the physical low scalar band. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff Local
open scoped ContDiff
variable {e M a c L c₀ q : ℝ} {ψ : ℝ → ℝ} {p : ℝ × ℝ}

theorem actualShell_eq (hM : 1 ≤ M) (hq : 0 < q) (hq' : 2*q ≤ 1)
    (ha : 2*q ≤ a) (hc : 2*q*(3*c₀) ≤ c)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hτ : 0 < p.1) (ht : 0 < p.2) :
    actualShell e M a c L c₀ ψ q p =
      (((1-actualBump (p.1/(1/M))) * actualFactors e M L c₀ ψ p * actualZ (p.1/q):ℝ):ℂ) := by
  rw [actualShell,ite_eq_left ⟨hτ,ht⟩]
  by_cases hz : actualZ (p.1/q) = 0
  · simp [hz]
  by_cases hrel : actualBump (tubeCoordinate e p/(c₀*p.1)) = 0
  · simp [actualFactors,hrel]
  have hτ' := (div_le_iff₀ hq).mp (actualZ_support (div_pos hτ hq) hz).2
  have hγ : |gamma (shearB e) p.1 p.2| ≤ 3*c₀ := by
    refine actual_detuning (show 1 ≤ shearB e from le_add_of_nonneg_right
      (by positivity : 0 ≤ e^2/4)) ht hτ (hτ'.trans hq') hc₀ hc₁ ?_
    rwa [tubeCoordinate,abs_of_pos ht] at hrel
  have ha' : 0 < a := hτ.trans_le (hτ'.trans ha)
  have hc' : 0 < c := (show 0 < 2*q*(3*c₀) by positivity).trans_le hc
  have hu : |p.1/(a*√M)| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_one (by positivity)]
    exact (hτ'.trans ha).trans (le_mul_of_one_le_right ha'.le (Real.one_le_sqrt.mpr hM))
  have hv : |detuningProduct e p / c| ≤ 1 := by
    rw [abs_div,abs_of_pos hc',div_le_one hc',detuningProduct_eq _ hτ.ne',
      abs_mul,abs_of_pos hτ]
    exact (mul_le_mul hτ' hγ (abs_nonneg _) (by positivity)).trans hc
  change (((1-actualBump (M*p.1))*actualBump (p.1/(a*√M))*
    actualBump (detuningProduct e p/c)*_ * _:ℝ):ℂ) = _
  rw [actualBump_plateau.one _ hu,actualBump_plateau.one _ hv,mul_one,mul_one,
    one_div,div_inv_eq_mul,mul_comm p.1]

def actualChart (H : VAmplitude) (x : VPoint) : ℂ := H x * (actualZ x.1.2.1:ℂ)

theorem actualChart_mask {l r u v : ℝ} {H : VAmplitude} (h : ChartMask l r u v H) :
    ChartMask l r u v (actualChart H) := by
  obtain ⟨S,hS,hs,hz⟩ := h.space
  refine ⟨?_,⟨S,hS,hs,?_⟩,?_⟩
  · have hb := actualBump_plateau.smooth
    have hh := h.smooth
    change ContDiff ℝ ∞ (fun x : VPoint => H x * (actualZ x.1.2.1:ℂ))
    refine hh.mul (Complex.ofRealCLM.contDiff.comp (f:=fun x : VPoint => actualZ x.1.2.1) ?_)
    unfold actualZ
    clear hh
    fun_prop
  · intro p hp g
    rw [actualChart,hz p hp g,zero_mul]
  · intro p g hg
    rw [actualChart,h.band p g hg,zero_mul]

theorem actualShell_pullback {s : Params} (hM : 1 ≤ s.R) (hq : 0 < s.q)
    (hq' : 2*s.q ≤ 1) (ha : 2*s.q ≤ a) (hc : 2*s.q*(3*c₀) ≤ c)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (H : VAmplitude) (ψE : ℝ → ℝ)
    (x : VPoint) (hz : 0 < x.1.2.1) (ht : 0 < (withG s x.2).time (shearB e) x.1.2.1) :
    lowLiteralMaskDot (shearB e) c₀ L actualBump ψ ψE (actualChart H) s x =
      H x * actualShell e s.R a c L c₀ ψ s.q
        (s.q*x.1.2.1,(withG s x.2).time (shearB e) x.1.2.1) *
        (ψE (x.1.2.2+s.rho^2*x.1.1) : ℂ) := by
  rw [actualShell_eq hM hq hq' ha hc hc₀ hc₁ (mul_pos hq hz) ht]
  simp only [lowLiteralMaskDot,lowPhysicalDetuneDot,actualFactors,tubeCoordinate,
    abs_of_pos ht,mul_div_cancel_left₀ _ hq.ne',actualChart,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end Flandrin.OpposingTemporal.Stationary.Low
