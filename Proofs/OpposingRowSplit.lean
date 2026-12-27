module
public import OpposingRadialCap

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

def energyExterior (E₀ E₁ C₁ C₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1-retainedEnergyShell E₀ E₁ C₁ C₀ p

theorem radial_energy_split {e R q l : ℝ} (he : 0 < e) (hR : 0 < R)
    (hq : 0 < q) (hl : 0 < l) (L η u : ℝ) (j ℓ : ℕ)
    {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz) (hχs : HasCompactSupport χ)
    (E₀ E₁ C₁ C₀ ρ ε : ℝ) (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    let B := fun E => radialBand e L R q η l u j ℓ χ χz E v f
    B (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) = B (energyExterior E₀ E₁ C₁ C₀) +
      B (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) := by
  intro B
  let X := energyExterior E₀ E₁ C₁ C₀
  let Y := retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε
  let J (M : ℝ × ℝ → ℝ) := retainedJointEntry e L R q η j ℓ χ χz M
    (retainedRescale (R*q^2) v) (retainedRescale (R*q^2) f)
  have hK := mul_pos hR (pow_pos hq 2)
  have hi (M : ℝ × ℝ → ℝ) (hM : Continuous M) :
      Integrable (J M) (retainedJointMeasure q l u) :=
    retained_joint_integrable he hR (mul_pos hq hl) j ℓ hχ hz hχs hM
      (retainedRescaledTest hK v hv).continuous (retainedRescaledTest hK f hf).continuous
      (retained_rescale_compact hK hv) (retained_rescale_compact hK hf)
  obtain ⟨hX,hY⟩ := retainedEnergy_smooth E₀ E₁ C₁ C₀ ρ ε
  change (∫ p, J (X+Y) p ∂retainedJointMeasure q l u) =
    (∫ p, J X p ∂retainedJointMeasure q l u) + ∫ p, J Y p ∂retainedJointMeasure q l u
  rw [← integral_add (hi X (continuous_const.sub hX.continuous)) (hi Y hY.continuous)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [J,retainedJointEntry,retainedOriginalModeValue,retainedOriginalMask,
    Pi.add_apply,Complex.ofReal_mul,Complex.ofReal_add]
  ring

#print axioms radial_energy_split
end Wigner.Opposing.Tube
