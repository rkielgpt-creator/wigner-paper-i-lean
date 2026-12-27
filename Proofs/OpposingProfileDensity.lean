module
public import OpposingProfileBare

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {a b c d r e a₁ c₁ L c₀ d₀ U V : ℝ} {p : Params} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψ ψE : ℝ → ℝ}

theorem profile_joint_eq (e a₁ c₁ L c₀ : ℝ) (j ℓ : ℕ) (χ ψ ψE : ℝ → ℝ) (H : VAmplitude)
    (p : Params) (v f : Data ℝ) :
    let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
    selectedJoint e j χ m ℓ ψE H p v f =
      selectedJoint e j χ (bareMask p.q m) ℓ ψE (actualChart H) p v f := by
  intro m
  funext x
  by_cases hx : m x.1 = 0
  · simp [selectedJoint,lowDensity,lowWeight,bareMask,hx]
  have hz : (actualZ (x.1.1/p.q):ℂ) ≠ 0 := actual_factor_nonzero hx
  simp only [selectedJoint,lowDensity,lowWeight,bareMask,selectedWeight,actualChart]
  field_simp

theorem profile_joint_integrable (hp : Panel a b c d r)
    (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hM : 1 ≤ p.R) (hq : 0 < p.q) (hq' : p.q ≤ 1)
    (hr : 0 < p.rho) (hr' : p.rho ≤ 1) (hd : d₀ ≤ 1)
    (hψ : ∀ τ, ψ τ ∈ Icc (0:ℝ) 1)
    (hm : LowMask (paperB e) p.q d₀ (actualShell e p.R a₁ c₁ L c₀ ψ p.q))
    (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (ℓ : ℕ) (v f : Data ℝ) :
    let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
    Integrable (selectedJoint e j χ m ℓ ψE H p v f) (lowJointMeasure m) := by
  intro m
  have hi := selectedJoint_integrable hp hh he hM hq hq' hr hr' hd
    (bare_low hm hψ) hj hχ hE hs ℓ v f
  rw [lowJointMeasure,bare_support] at hi
  rw [profile_joint_eq]
  exact hi

#print axioms profile_joint_eq
#print axioms profile_joint_integrable
end Flandrin.OpposingTemporal.Stationary.Low
