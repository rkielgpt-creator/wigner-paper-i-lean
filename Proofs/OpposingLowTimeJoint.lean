module
public import OpposingLowTimeCover

@[expose] public section

/-! Joint integrability of the physical signed bands on arbitrary
radial L² test data. The auxiliary cover is removed exactly. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask lowWeight)
open Flandrin.OpposingShell (Data)
open scoped Real Interval ComplexConjugate
variable {a b c d r e d₀ : ℝ} {p : Params} {H : VAmplitude}
variable {j : ℕ} {χ ψE : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

def selectedJoint (e : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (ψE : ℝ → ℝ) (H : VAmplitude) (p : Params) (v f : Data ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  lowDensity e p.R j χ m ℓ x.1 x.2.1 x.2.2 *
    (selectedWeight e ψE H p x.2.1 x.2.2 x.1 * (conj (v x.2.1)*f x.2.2))

theorem selectedJoint_integrable (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (he : 0 < e) (hM : 1 ≤ p.R) (hq : 0 < p.q) (hq' : p.q ≤ 1)
    (hr : 0 < p.rho) (hr' : p.rho ≤ 1) (hd : d₀ ≤ 1) (hm : LowMask (paperB e) p.q d₀ m)
    (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (ℓ : ℕ) (v f : Data ℝ) :
    Integrable (selectedJoint e j χ m ℓ ψE H p v f) (lowJointMeasure m) := by
  have hT := Real.sqrt_pos.mpr (((hp.margin.trans hp.left).trans_le hp.input).trans_le
    (le_max_left b d))
  have hi := lowJoint_integrable he hM hq hq' hd hT hm hj hχ hs (√c) ℓ v f
  obtain ⟨hm',C,hC⟩ := selectedWeight_control hh hE e p
  refine (hi.mul_bdd hm'.aestronglyMeasurable (ae_of_all _ hC)).congr ?_
  filter_upwards with x
  by_cases hz : selectedWeight e ψE H p x.2.1 x.2.2 x.1 = 0
  · simp only [selectedJoint,hz,mul_zero,zero_mul]
  have hc := selectedWeight_cover hp hh (zero_lt_one.trans_le hM) hq hr hr' hz
  simp only [lowJoint,selectedJoint,show lowEnergyMask p.R p.q (√c) (√(max b d)) x.2 = 1 from hc,
    one_mul]
  ring

theorem low_positive_pair (G : ℝ → ℝ → ℂ) (v f : positiveEnergy) :
    (∫ U, conj ((v:Data ℝ) U) * energyAction G (f:Data ℝ) U) =
      ∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ), G U V * (conj ((v:Data ℝ) U)*(f:Data ℝ) V) := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [positiveEnergy_ae v] with U hu
  by_cases hU : U ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hU,energyAction,← integral_const_mul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [positiveEnergy_ae f] with V hv
    by_cases hV : V ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hV]
      ring
    rw [indicator_of_notMem hV,hv (not_lt.mp hV),mul_zero,mul_zero]
  rw [indicator_of_notMem hU,hu (not_lt.mp hU),map_zero,zero_mul]

end Flandrin.OpposingTemporal.Stationary.Low
