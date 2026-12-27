module
public import OpposingLowBandMajor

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

def bandMass (p : Params) := p.lambda^2 * p.rho^2 * p.eta

def scalarBandPair (G : Params → ℕ → ℝ → ℝ → ℂ) (p : Params) (ℓ : ℕ)
    (v f : positiveEnergy) :=
  ∫ U, conj ((v:Data ℝ) U) * energyAction (G p (ℓ+1)) (f:Data ℝ) U

theorem actual_band_cost (hp : Panel a b c d r) (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Params), 1 ≤ p.R → 0 < p.q → p.q ≤ 1 →
      0 < p.rho → p.rho ≤ 1 → 0 < p.eta →
      ∀ (a₁ c₁ L c₀ : ℝ) (ψ : ℝ → ℝ), (∀ τ, ψ τ ∈ Icc (0:ℝ) 1) →
      LowMask (paperB e) p.q 1 (actualShell e p.R a₁ c₁ L c₀ ψ p.q) →
      ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖scalarBandPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) p ℓ v f‖ ≤
        C * bandMass p * (‖v‖*‖f‖) := by
  obtain ⟨B,hB,hb⟩ := lowWeight_bound hj hχ hs
  obtain ⟨C,hC,hc⟩ := selected_uniform hp hh hE
  have hβ := zero_lt_one.trans_le (shearB_one_le e)
  have hd := (hp.margin.trans hp.right).trans_le hp.output
  have hb' := (hp.margin.trans hp.left).trans_le hp.input
  refine ⟨6*32*shearB e*B*Real.pi^2*C*d*b,by positivity,?_⟩
  intro p hM hq hq' hρ hρ' hη a₁ c₁ L c₀ ψ hψ hm ℓ v f
  let m := actualShell e p.R a₁ c₁ L c₀ ψ p.q
  have hr := zero_lt_one.trans_le hM
  have hi := profile_joint_integrable hp hh he hM hq hq' hρ hρ' le_rfl hψ
    hm hj hχ hE hs ℓ v f
  have ha : 0 ≤ inputScale p*b := by unfold inputScale; positivity
  have hw : 0 ≤ bandWidth e p := by unfold bandWidth; positivity
  obtain ⟨hi',hz⟩ := stripMajor_integrable e hq ha hw
    (show 0 ≤ B*(p.q^2)⁻¹*Real.pi^2*C by positivity) (mul_nonneg hd.le hr.le) m v f
  unfold scalarBandPair
  rw [profile_time_pair hh hr hq hη v f hi,profile_joint_eq]
  refine (norm_integral_le_of_norm_le hi' ?_).trans (hz.trans_eq ?_)
  · unfold lowJointMeasure positiveVolume
    rw [Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_support hm.measurable).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with x hx
    have hx' : x.1 ∈ Function.support (bareMask p.q m) := by
      unfold m; rw [bare_support]; exact hx.1
    have ht : 0 < x.1.2 := by
      by_contra hn
      have hhx : m x.1 ≠ 0 := hx.1
      exact hhx (by simp [m,actualShell,hn])
    have hm' := bare_low hm hψ
    exact selected_band_major hh hr hq hρ hη hm' hB (hb _ hM _ hm'.bound) hC
      (hc p hρ hρ' e) ℓ v f hx' ht hx.2.1 hx.2.2
  · change _ = _ * _ * (‖(v:Data ℝ)‖*‖(f:Data ℝ)‖)
    unfold bandMass bandWidth Params.lambda inputScale
    field_simp

end Flandrin.OpposingTemporal.Stationary.Low
