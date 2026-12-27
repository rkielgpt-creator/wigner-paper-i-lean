module
public import OpposingProfileZero

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M a₁ c₁ L c₀ δ s T : ℝ} {j : ℕ} {ψ χ : ℝ → ℝ} {I : Finset ℤ} {i : ℤ}

/-- The two finite partitions recover the physical radial pairing
exactly, for every harmonic mode and every positive-energy input
supported above the tiny-input threshold. -/
theorem profile_scalar_partition (G : ProfileGrid M c₀ δ T) (hi : i ∈ I)
    (hs : 0 < s) (hT : 0 < T) (he : 0 < e) (hM : 1 ≤ M)
    (hq' : 2*dyadic i ≤ 1) (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1/24)
    (hψ : Continuous ψ) (hb : ∀ τ, ψ τ ∈ Icc (0:ℝ) 1)
    (hj : j ≤ 2) (hχ : Continuous χ)
    (hz : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (ℓ : ℕ) (v f : positiveEnergy)
    (hf : ∀ᵐ V, V < tinyEnergy M (dyadic i) → (f:Data ℝ) V = 0) :
    let m := actualShell e M a₁ c₁ L c₀ ψ (dyadic i)
    retainedLowPair e M (dyadic i) s T 1 j χ m ℓ (v:Data ℝ) (f:Data ℝ) =
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ (fun _ => 1) (shellProfile s T))
        M (profileTriples G I) i (ℓ+1) v f := by
  intro m
  obtain ⟨r,hp⟩ := profile_panel hs hT
  have hm : LowMask (paperB e) (dyadic i) 1 m :=
    actualShell_low (dyadic_pos _) hq' hc (by linarith) (by linarith) hψ hb
  apply sub_eq_zero.mp
  rw [profile_residual_pair hp (profile_chart hs hT) he hM hT le_rfl hb hj hχ
    continuous_const hz (profileTriples G I) (fun p h => (profile_triples_bounds G I p h).2.2)
    i (by linarith [dyadic_pos i]) hm]
  exact profile_residual_zero G hi hs hT (zero_lt_one.trans_le hM) hq' hL hc
    (by linarith) hψ j ℓ v f hf

#print axioms profile_scalar_partition
end Flandrin.OpposingTemporal.Stationary.Low
