module
public import OpposingProfileDensity

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {a b c d e a₁ c₁ L c₀ U V : ℝ} {p : Params} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψ ψE : ℝ → ℝ}

theorem profile_band_gate (hh : ChartMask a b c d (actualChart H)) {x : ℝ × ℝ}
    (hn : 2 < |gamma (shearB e) x.1 x.2/p.eta|) :
    selectedDensity e a₁ c₁ L c₀ j ℓ χ ψ ψE H p U V x = 0 := by
  by_cases hz : actualShell e p.R a₁ c₁ L c₀ ψ p.q x = 0
  · simp only [selectedDensity,lowDensity,lowWeight,hz,zero_mul]
  have h := hh.band (V/inputScale p,x.1/p.q,U/p.R)
    (gamma (shearB e) x.1 x.2/p.eta) (fun h => hn.not_ge h.2)
  rw [actualChart] at h
  have ht := (mul_eq_zero.mp h).resolve_right (actual_factor_nonzero hz)
  simp only [selectedDensity,selectedWeight,ht,zero_mul,mul_zero]

/-- Exact temporal conversion with support required only after
multiplication by the temporal partition. -/
theorem profile_time_column (hh : ChartMask a b c d (actualChart H))
    (hr : 0 < p.R) (hq : 0 < p.q) (hη : 0 < p.eta) (hU : 0 < U) (hV : 0 < V)
    (w : ℂ) :
    let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
    let F := fun x => lowDensity e p.R j χ m ℓ x U V * (selectedWeight e ψE H p U V x * w)
    IntegrableOn F (Function.support m) volume →
    (∫ x in Function.support m, F x) = actualBand e a₁ c₁ L c₀ j χ ψ ψE H p (ℓ+1) U V * w := by
  intro m F hi
  let G := selectedDensity e a₁ c₁ L c₀ j ℓ χ ψ ψE H p U V
  have hz : ∀ x ∉ Function.support m, F x = 0 := by
    intro x hx
    simp only [F,lowDensity,lowWeight,Function.notMem_support.mp hx,zero_mul]
  have hi' := hi.integrable_of_forall_notMem_eq_zero hz
  have he (x) (hx : x ∉ Icc (p.q*(1/2)) (p.q*2) ×ˢ Ioi (0:ℝ)) : F x = 0 :=
    hz _ (fun h => hx (actualShell_rectangle hq h))
  have hF : F = fun x => G x * w := funext fun x => (mul_assoc _ _ _).symm
  have hi'' := hi'.integrableOn (s:=Icc (p.q*(1/2)) (p.q*2) ×ˢ Ioi (0:ℝ))
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi''
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hi'',hF]
  simp only [integral_mul_const]
  apply congrArg (· * w)
  rw [wide_positive_chart (show 0 < shearB e from paperB_pos e) hq hη
      (by norm_num : (0:ℝ) < 1/2) (fun τ t => G (τ,t))
      (fun τ _ t _ h => profile_band_gate (x:=(τ,t)) hh h),
    actualBand,radialBand,intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 2),
    ← integral_const_mul,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz'
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (-2:ℝ) ≤ 2),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro g _
  dsimp only
  rw [low_chart_time]
  exact low_selected_density hr hq hη hU hV e a₁ c₁ L c₀ j ℓ χ ψ ψE H
    ((by norm_num : (0:ℝ) < 1/2).trans hz'.1) g

#print axioms profile_band_gate
#print axioms profile_time_column
end Flandrin.OpposingTemporal.Stationary.Low
