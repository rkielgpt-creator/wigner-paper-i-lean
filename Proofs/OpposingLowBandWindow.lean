module
public import OpposingLowBandCost

@[expose] public section

/-! A direct estimate of the actual signed-band form on arbitrary
positive radial data with its full λ²ρ²η dependence. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e B C d₀ a₁ c₁ L c₀ : ℝ} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψE ψ : ℝ → ℝ} {m : ℝ × ℝ → ℂ} {p : Params}

theorem scalarBandPair_window (hh : ChartMask a b c d (actualChart H))
    (hq : 0 < p.q) (hp : 0 < inputScale p) (v f : positiveEnergy) :
    let G := actualBand e a₁ c₁ L c₀ j χ ψ ψE H
    scalarBandPair G p ℓ v f =
      scalarBandPair G p ℓ v (energyCut (posOp (energyWindow a b (inputScale p)) (f:Data ℝ))) := by
  intro G
  let W := energyWindow a b (inputScale p)
  unfold scalarBandPair
  apply integral_congr_ae
  filter_upwards with U
  apply congrArg (conj ((v:Data ℝ) U) * ·)
  apply integral_congr_ae
  filter_upwards [pos_ae positiveMask (posOp W (f:Data ℝ)),pos_ae W (f:Data ℝ),
    positiveEnergy_ae f] with V hv hw hf
  change G p (ℓ+1) U V * (f:Data ℝ) V =
    G p (ℓ+1) U V * posOp positiveMask (posOp W (f:Data ℝ)) V
  rw [hv,hw]
  by_cases h : V ∈ Icc (inputScale p*a) (inputScale p*b)
  · rcases lt_or_ge 0 V with h0|h0
    · simp [positiveMask,W,energyWindow,h,h0]
    · simp [hf h0]
  · have hz : G p (ℓ+1) U V = 0 := actual_profile_input hh _ _ _ _ _ _ _ _ _ hq hp _ _ _ h
    simp [hz]

theorem actual_band_window_cost (hp : Panel a b c d r) (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Params), 1 ≤ p.R → 0 < p.q → p.q ≤ 1 →
      0 < p.rho → p.rho ≤ 1 → 0 < p.eta →
      ∀ (a₁ c₁ L c₀ : ℝ) (ψ : ℝ → ℝ), (∀ τ, ψ τ ∈ Icc (0:ℝ) 1) →
      LowMask (paperB e) p.q 1 (actualShell e p.R a₁ c₁ L c₀ ψ p.q) →
      ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖scalarBandPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) p ℓ v f‖ ≤
        C * bandMass p * (‖v‖ * ‖posOp (energyWindow a b (inputScale p)) (f:Data ℝ)‖) := by
  obtain ⟨C,hC,hb⟩ := actual_band_cost hp hh he hj hχ hE hs
  refine ⟨C,hC,?_⟩
  intro p hM hq hq' hρ hρ' hη a₁ c₁ L c₀ ψ hψ hm ℓ v f
  have hr := zero_lt_one.trans_le hM
  have hscale : 0 < inputScale p := by unfold inputScale; positivity
  have hw : 0 ≤ C * bandMass p := by unfold bandMass; positivity
  rw [scalarBandPair_window hh hq hscale]
  refine (hb p hM hq hq' hρ hρ' hη a₁ c₁ L c₀ ψ hψ hm ℓ v _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((energyCut.le_of_opNorm_le energyCut_norm _).trans_eq
      (one_mul _)) (norm_nonneg _)) hw

end Flandrin.OpposingTemporal.Stationary.Low
