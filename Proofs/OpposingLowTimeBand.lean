module
public import OpposingLowTimeSelection

@[expose] public section

/-! Every physical low band on its original positive time quadrant.
There is no relation between the scales q and η in this identity. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (lowWeight)
open scoped Interval ComplexConjugate
variable {a b c d U V : ℝ} {p : Params} {H : VAmplitude}

def selectedDensity (e a₁ c₁ L c₀ : ℝ) (j ℓ : ℕ) (χ ψ ψE : ℝ → ℝ)
    (H : VAmplitude) (p : Params) (U V : ℝ) (x : ℝ × ℝ) : ℂ :=
  lowDensity e p.R j χ (actualShell e p.R a₁ c₁ L c₀ ψ p.q) ℓ x U V *
    selectedWeight e ψE H p U V x

theorem actualBand_time (hh : ChartMask a b c d H)
    (hr : 0 < p.R) (hq : 0 < p.q) (hη : 0 < p.eta) (hU : 0 < U) (hV : 0 < V)
    (e a₁ c₁ L c₀ : ℝ) (j ℓ : ℕ) (χ ψ ψE : ℝ → ℝ) :
    actualBand e a₁ c₁ L c₀ j χ ψ ψE H p (ℓ+1) U V =
      ∫ τ in Icc (p.q*(1/2)) (p.q*2), ∫ t in Ioi (0:ℝ),
        selectedDensity e a₁ c₁ L c₀ j ℓ χ ψ ψE H p U V (τ,t) := by
  let F := selectedDensity e a₁ c₁ L c₀ j ℓ χ ψ ψE H p U V
  have hoff (τ) (_ : τ ∈ Icc (p.q*(1/2)) (p.q*2)) (t : ℝ) (_ : 0 < t)
      (hg : 2 < |gamma (shearB e) τ t/p.eta|) : F (τ,t) = 0 := by
    have hn : gamma (shearB e) τ t/p.eta ∉ gBand := fun h => hg.not_ge h.2
    simp only [F,selectedDensity,selectedWeight,hh.band _ _ hn,zero_mul,mul_zero]
  rw [wide_positive_chart (show 0 < shearB e from paperB_pos e) hq hη
      (by norm_num : (0:ℝ) < 1/2) (fun τ t => F (τ,t)) hoff,
    actualBand,radialBand,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 2),
    ← integral_const_mul,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro g _
  dsimp only
  rw [low_chart_time]
  exact (low_selected_density hr hq hη hU hV e a₁ c₁ L c₀ j ℓ χ ψ ψE H
    ((by norm_num : (0:ℝ) < 1/2).trans hz.1) g).symm

end Flandrin.OpposingTemporal.Stationary.Low
