module
public import OpposingProfileTime

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {a b c d e a₁ c₁ L c₀ : ℝ} {p : Params} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψ ψE : ℝ → ℝ}

theorem profile_time_pair (hh : ChartMask a b c d (actualChart H))
    (hr : 0 < p.R) (hq : 0 < p.q) (hη : 0 < p.eta) (v f : positiveEnergy) :
    let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
    let D := selectedJoint e j χ m ℓ ψE H p (v:Data ℝ) (f:Data ℝ)
    Integrable D (lowJointMeasure m) →
    (∫ U, conj ((v:Data ℝ) U) * energyAction
      (actualBand e a₁ c₁ L c₀ j χ ψ ψE H p (ℓ+1)) (f:Data ℝ) U) =
      ∫ x, D x ∂lowJointMeasure m := by
  intro m D hi
  unfold lowJointMeasure at hi ⊢
  rw [low_positive_pair,integral_prod_symm _ hi,integral_prod _ hi.integral_prod_right]
  have ha := Measure.ae_ae_of_ae_prod hi.prod_left_ae
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ha] with U hU hu
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hu] with V hV hv
  exact (profile_time_column (e:=e) (a₁:=a₁) (c₁:=c₁) (L:=L) (c₀:=c₀) (ψ:=ψ)
    (j:=j) (ℓ:=ℓ) (χ:=χ) (ψE:=ψE) hh hr hq hη hU hV
    (conj ((v:Data ℝ) U)*(f:Data ℝ) V) hv).symm

#print axioms profile_time_pair
end Flandrin.OpposingTemporal.Stationary.Low
