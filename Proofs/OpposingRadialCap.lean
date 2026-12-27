module
public import OpposingRadialResidual

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

/-- The intermediate and high parts need only a scalar, fixed-degree
bound on the joint energy integral. This includes unbounded energies. -/
theorem residual_scalar_bound {e R l L E₀ E₁ C₁ C₀ ρ η C : ℝ}
    {j n : ℕ} {s t : Finset ℕ} {w : ℕ → Finset ℕ}
    {χ : ℝ → ℝ} {T : PhysOp 4}
    (he : 0 < e) (hR : 0 < R) (hl : 0 < l)
    (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hC : 0 ≤ C)
    (hT : RetainedSubsetRealization e L R l j χ n s t w
      (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) T)
    (h : ∀ (ℓ : ℕ) (v f : 𝓢(ℝ,ℂ)), HasCompactSupport (v:ℝ → ℂ) →
      HasCompactSupport (f:ℝ → ℂ) → (∀ u, u ≤ 0 → v u = 0) → (∀ u, u ≤ 0 → f u = 0) →
      ‖radialSum e L R l j ℓ χ n s t w (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) v f‖ ≤
        C * (‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖)) : ‖T‖ ≤ C := by
  let E := retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η
  have hE : Continuous E := by
    unfold E
    rw [retained_energy_residual_eq]
    exact (continuous_const.sub (retainedRatioPanel_continuous _ _ _ _ _ _ _)).sub
      (retainedRatioPanel_continuous _ _ _ _ _ _ _)
  have hB (p : ℝ × ℝ) : |E p| ≤ (1+1)+1 := by
    unfold E
    rw [retained_energy_residual_eq,Pi.sub_apply,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (by simp) (retained_ratio_abs _ _ _ _ _ _ _ p)))
      (retained_ratio_abs _ _ _ _ _ _ _ p))
  apply physical_of_scalar_tests hC
  intro ℓ V hv F hf
  obtain ⟨v,hv,hvp,hev⟩ := hv
  obtain ⟨f,hf,hfp,hef⟩ := hf
  refine ⟨radialSum e L R l j ℓ χ n s t w E v f,?_,?_⟩
  · have hn := h ℓ v f hv hf hvp hfp
    rw [hev,hef] at hn
    exact hn
  intro a b
  change ⟪retainedPhysicalTensor a (V:Data ℝ),T (retainedPhysicalTensor
    (angularZonalProj ℓ b) (F:Data ℝ))⟫_ℂ = _
  rw [← hev,← hef]
  exact (hT ℓ a b v f hv hf hvp hfp).trans
    (radial_sum_pair he hR hl hχ hχs hE hB L j ℓ n s t w a b v f hv hf)

#print axioms residual_scalar_bound
end Wigner.Opposing.Tube
