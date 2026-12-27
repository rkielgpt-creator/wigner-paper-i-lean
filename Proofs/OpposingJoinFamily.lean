module
public import OpposingLowBandEndpoint

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {a b c d e δ μ K L c₀ l ε : ℝ} {H : VAmplitude}

def chosenMask (e L c₀ l : ℝ) (H : VAmplitude) :=
  lowLiteralMaskDot (shearB e) c₀ L actualBump (fun τ => retainedCut (τ/l))
    (fun _ => 1) (actualChart H)

def chosenBand (e L c₀ l : ℝ) (j : ℕ) (χ : ℝ → ℝ) (H : VAmplitude) :=
  actualBand e (1/2) l L c₀ j χ (fun τ => retainedCut (τ/l)) (fun _ => 1) H

abbrev IndexFamily (e ε L K : ℝ) :=
  {p : Params // Shell ε (L/(16*shearB e)) p ∧ p.eta ≤ K*p.rho}

theorem chosen_uniform (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hh : ChartMask a b c d (actualChart H))
    (K l : ℝ) :
    UniformChartMaskDot a b c d (fun i : IndexFamily e ε L K =>
      chosenMask e L c₀ l H i.val) :=
  lowLiteralMask_uniform_dot hb hd hc hL actualBump_plateau
    (retained_cut_smooth.comp (show ContDiff ℝ ∞ (fun τ : ℝ => τ/l) by fun_prop))
    contDiff_const hh (fun i => i.property.1)

/-- The same index family works simultaneously for all levels and
arbitrary subcollections of the comparable dyadic triples. -/
theorem chosen_capture (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ)
    (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1/24)
    (hl : 0 < l) (hl' : l ≤ 1/16) (hcε : 5*c₀ ≤ ε) (hlε : 4*l ≤ ε)
    (hh : ChartMask a b c d (actualChart H)) (j : ℕ) (χ : ℝ → ℝ)
    {s : Params} (hM : 1 ≤ s.R) (hq : 0 < s.q) (hq' : s.q ≤ 4*l)
    (he : 0 < s.eta) (he' : 2*s.eta ≤ δ) (hg : s.g ∈ gBand)
    (hr : 0 < s.rho) (hr' : s.rho ≤ 1) (hK : s.eta ≤ K*s.rho) :
    (∀ n u v, chosenBand e L c₀ l j χ H s n u v = 0) ∨
    ∃ i : IndexFamily e ε L K, i.val = s ∧ ∀ n,
      chosenBand e L c₀ l j χ H s n =
      radialBand e j (Complex.ofRealCLM ∘ χ) (chosenMask e L c₀ l H i.val) n s := by
  have hτ (x : ℝ) (hx : 2*l < x) : retainedCut (x/l) = 0 :=
    retained_cut_zero _ (((le_div_iff₀ hl).mpr hx.le).trans (le_abs_self _))
  have hc₁ : c₀ ≤ 1 := by linarith
  have hq₀ : 2*s.q ≤ 1/2 := by linarith
  have hl₀ : 2*s.q*(3*c₀) ≤ l := by nlinarith [mul_le_mul_of_nonneg_left hc' hq.le]
  have heq (n : ℕ) : chosenBand e L c₀ l j χ H s n =
      radialBand e j (Complex.ofRealCLM ∘ χ) (chosenMask e L c₀ l H s) n s := by
    funext u v
    exact (actualBand_eq (ψ:=fun τ => retainedCut (τ/l)) hb hM hq (by linarith)
      (by linarith) (by rwa [abs_of_pos he]) hq₀ hl₀ hc hc₁ j n _ H (fun _ => 1) u v).symm
  by_cases hn : ∃ x, chosenMask e L c₀ l H s x ≠ 0
  · obtain ⟨_,hη⟩ := lowLiteralMask_active_small_dot hb.base hc hc₁
      (by linarith : 2*l ≤ 1/4) hτ actualBump_plateau hh hq he hn
    have hguard := lowLiteralMask_shell_guard_dot hb hd hL actualBump_plateau hh hM hq
      (hq'.trans hlε) he (hη.trans hcε) hr hr' hg hn
    exact Or.inr ⟨⟨s,hguard,hK⟩,rfl,heq⟩
  · push Not at hn
    left
    intro n u v
    rw [heq]
    simp only [radialBand,hn,zero_mul,mul_zero,intervalIntegral.integral_zero]

end Flandrin.OpposingTemporal.Stationary.Low
