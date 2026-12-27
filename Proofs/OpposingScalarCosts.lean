module
public import OpposingAllRows

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap


/-- For a fixed harmonic degree it suffices to sum the middle energies
at each frequency and estimate the unbounded exterior one cell at a time. -/
theorem radial_estimates_on_cap {e R l L E₀ E₁ C₁ C₀ ρ ε C D H : ℝ} {j ℓ n N K : ℕ}
    {χ : ℝ → ℝ} (he : 0 < e) (hR : 1 ≤ R) (hl : 0 < l)
    (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {v f : 𝓢(ℝ,ℂ)} (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ))
    (hC : 0 ≤ C) :
    let s := liveDetunings R D K
    let W := ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖
    RowEstimates e L R 1 l (2*unequalQ n) j ℓ χ (retainedIntermediate l n)
      E₀ E₁ C₁ C₀ ρ ε v f s (C*W) (C*W) →
    (∀ m ∈ Finset.Ioc n N, RowEstimates e L R (unequalQ m) (1/2) 2 j ℓ χ retainedShell
      E₀ E₁ C₁ C₀ ρ ε v f (cappedBands s H m) (C*W) (C*W)) →
    ‖radialSum e L R l j ℓ χ n s (Finset.Ioc n N) (cappedBands s H)
      (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) v f‖ ≤ |radialConstant C C| * W := by
  intro s W hI hH
  have hW : 0 ≤ W := by unfold W; positivity
  have hs (k : ℕ) (hk : k ∈ s) := (live_detunings_iff.mp hk).2.1
  have hw : ∀ m ∈ Finset.Ioc n N, ∀ k ∈ cappedBands s H m, (2:ℝ)^k ≤ R :=
    fun _ _ k hk => hs k (Finset.mem_filter.mp hk).1
  have hCW := mul_nonneg hC hW
  refine (radial_sum_of_estimates he hR hl hχ hχs hv hf hs hw hCW hCW hI hH).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hW)
  unfold radialConstant
  exact le_of_eq (by ring)

#print axioms radial_estimates_on_cap
end Wigner.Opposing.Tube
