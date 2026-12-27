module
public import OpposingProfileSelect

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M a₁ c₁ L c₀ δ s T U V : ℝ} {ψ : ℝ → ℝ} {I : Finset ℤ} {i : ℤ}

theorem profile_partition (G : ProfileGrid M c₀ δ T) (hi : i ∈ I)
    (hs : 0 < s) (hT : 0 < T) (hM : 0 < M)
    (hq' : 2*dyadic i ≤ 1) (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1)
    {p : ℝ × ℝ} (hp : actualShell e M a₁ c₁ L c₀ ψ (dyadic i) p ≠ 0)
    (hU : 0 < U) (hV : 0 < V) (ht : tinyEnergy M (dyadic i) ≤ V) :
    residualWeight e M s T (fun _ => 1) (shellProfile s T) (profileTriples G I) i
      (p,U,V) = 0 := by
  have hq := dyadic_pos i
  obtain ⟨hz,_,hu⟩ := actualShell_support hq hq' hc hc' hp
  have he := G.eta_sum _ (profile_detuning_floor hM hq hq' hL hc hc' hp) hu
  have hr := G.rho_sum _ (profile_tiny_lower hM hq (by linarith) ht)
  rw [residualWeight,profile_triples_sum G hi,sub_eq_zero,profile_low_mask hM]
  simp only [profile_select hs hT hM hU hV i _ _ hz,← Complex.ofReal_sum]
  simp only [← Finset.mul_sum,hr,← Finset.sum_mul,he,mul_one]

#print axioms profile_partition
end Flandrin.OpposingTemporal.Stationary.Low
