module
public import OpposingLowTimeJoint

@[expose] public section

/-! Identification of the entire physical integral with the low band.
The only integrability used in the time exchange is that of the
joint density on the original measure. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask lowWeight)
open Flandrin.OpposingShell (Data)
open scoped Real Interval ComplexConjugate
variable {a b c d e a₁ c₁ L c₀ U V : ℝ} {p : Params} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψ ψE : ℝ → ℝ}

theorem actualShell_rectangle (hq : 0 < p.q) {x : ℝ × ℝ}
    (h : actualShell e p.R a₁ c₁ L c₀ ψ p.q x ≠ 0) :
    x ∈ Icc (p.q*(1/2)) (p.q*2) ×ˢ Ioi (0:ℝ) := by
  unfold actualShell at h
  split at h
  next hx =>
    have hz : actualZ (x.1/p.q) ≠ 0 := fun he => h (by rw [he,mul_zero,Complex.ofReal_zero])
    have hs := actualZ_support (div_pos hx.1 hq) hz
    exact ⟨⟨by rw [mul_comm];exact (le_div_iff₀ hq).mp hs.1,
      by rw [mul_comm];exact (div_le_iff₀ hq).mp hs.2⟩,hx.2⟩
  next => exact (h rfl).elim

theorem selected_time_column (hh : ChartMask a b c d H)
    (hr : 0 < p.R) (hq : 0 < p.q) (hη : 0 < p.eta) (hU : 0 < U) (hV : 0 < V)
    (z : ℂ) :
    let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
    let F := fun x => lowDensity e p.R j χ m ℓ x U V * (selectedWeight e ψE H p U V x * z)
    IntegrableOn F (Function.support m) volume →
    (∫ x in Function.support m, F x) = actualBand e a₁ c₁ L c₀ j χ ψ ψE H p (ℓ+1) U V * z := by
  intro m F hi
  have hz : ∀ x ∉ Function.support m, F x = 0 := by
    intro x hx
    simp only [F,lowDensity,lowWeight,Function.notMem_support.mp hx,zero_mul]
  have hx := hi.integrable_of_forall_notMem_eq_zero hz
  rw [Measure.volume_eq_prod] at hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,Measure.volume_eq_prod,integral_prod F hx,
    actualBand_time hh hr hq hη hU hV,← integral_mul_const]
  have he : ∀ τ ∉ Icc (p.q*(1/2)) (p.q*2), (∫ t, F (τ,t)) = 0 := by
    intro τ hτ
    apply integral_eq_zero_of_ae
    filter_upwards with t
    exact hz _ (fun h => hτ (actualShell_rectangle hq h).1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ _
  dsimp only
  have ht : ∀ t ∉ Ioi (0:ℝ), F (τ,t) = 0 :=
    fun _ hh' => hz _ (fun h => hh' (actualShell_rectangle hq h).2)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ht,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  exact (mul_assoc _ _ _).symm

theorem selected_time_pair (hh : ChartMask a b c d H)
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
  exact (selected_time_column (e:=e) (a₁:=a₁) (c₁:=c₁) (L:=L) (c₀:=c₀) (ψ:=ψ)
    (j:=j) (ℓ:=ℓ) (χ:=χ) (ψE:=ψE) hh hr hq hη hU hV
    (conj ((v:Data ℝ) U)*(f:Data ℝ) V) hv).symm

end Flandrin.OpposingTemporal.Stationary.Low
