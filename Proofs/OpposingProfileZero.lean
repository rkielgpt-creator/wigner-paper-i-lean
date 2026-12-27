module
public import OpposingProfileResidual
public import OpposingProfilePartition

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M a₁ c₁ L c₀ δ s T : ℝ} {ψ χ : ℝ → ℝ} {I : Finset ℤ} {i : ℤ}

theorem profile_residual_zero (G : ProfileGrid M c₀ δ T) (hi : i ∈ I)
    (hs : 0 < s) (hT : 0 < T) (hM : 0 < M)
    (hq' : 2*dyadic i ≤ 1) (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    (hψ : Continuous ψ) (j ℓ : ℕ) (v f : Data ℝ)
    (hf : ∀ᵐ V, V < tinyEnergy M (dyadic i) → f V = 0) :
    residualPair e M s T j χ (actualShell e M a₁ c₁ L c₀ ψ (dyadic i))
      ℓ (fun _ => 1) (shellProfile s T) (profileTriples G I) i v f = 0 := by
  let m := actualShell e M a₁ c₁ L c₀ ψ (dyadic i)
  have hm : Measurable m := actualShell_measurable hψ
  have hf' : ∀ᵐ x ∂lowJointMeasure m, x.2.2 < tinyEnergy M (dyadic i) → f x.2.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae hf))
  have hu : ∀ᵐ x ∂lowJointMeasure m, x.1 ∈ Function.support m ∧ 0 < x.2.1 ∧ 0 < x.2.2 := by
    rw [lowJointMeasure,positiveVolume,Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem ((measurableSet_support hm).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))
  apply integral_eq_zero_of_ae
  filter_upwards [hu,hf'] with x hx hv
  rcases lt_or_ge x.2.2 (tinyEnergy M (dyadic i)) with ht|ht
  · simp [hv ht]
  have hh := profile_partition G hi hs hT hM hq' hL hc hc' hx.1 hx.2.1 hx.2.2 ht
  rw [show x = (x.1,x.2.1,x.2.2) from rfl,hh,zero_mul,mul_zero,Pi.zero_apply]

#print axioms profile_residual_zero
end Flandrin.OpposingTemporal.Stationary.Low
