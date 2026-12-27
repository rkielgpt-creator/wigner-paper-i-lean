module
public import QuadricsResponseIntegrable
public import CauchyWindow

@[expose] public section
namespace Flandrin
open MeasureTheory Real Finset
noncomputable section
theorem response_mass_lower (d:ℕ) {e b r:ℝ} (he:0<e) (hb:0<b) (hr:0<r) (hD:1≤widthD r) :
 (2*e/(e^2+9)/Real.pi)*(peakGain b*Real.sqrt (widthD r))^d/(widthD r)^2 ≤
 ∫v:ℝ,cauchyFreq ((widthD r)⁻¹*e) v*
   (squeezeResponse (widthD r)⁻¹ b (-(2*Real.pi*v)) (widthK r) (widthA r))^d := by
  let D:=widthD r
  have hp:=widthD_pos hr
  have hk:=width_positive hr
  let L:=peakGain b*Real.sqrt D
  have hL:0≤L:=by dsimp [L,D,peakGain];positivity
  let W (v:ℝ) := (squeezeResponse D⁻¹ b (-(2*Real.pi*v)) (widthK r) (widthA r))^d
  obtain ⟨B,hB⟩:=response_bounds (inv_pos.mpr hp) hb _ _ hk.1 hk.2
  have hW (v:ℝ) : 0≤W v := pow_nonneg (hB _).1 d
  have heq : e/D=D⁻¹*e:=by ring
  have hi:Integrable (fun v:ℝ=>cauchyFreq (e/D) v*W v) := by
    rw [heq];exact response_cauchy_integrable d (inv_pos.mpr hp) he hb _ _ hk.1 hk.2
  have hw (v:ℝ) (hv:|2*Real.pi*v+widthGamma r|≤1/D) : L^d ≤ W v := by
    apply pow_le_pow_left₀ hL _ d
    apply width_resonance hr hb
    simpa only [sub_neg_eq_add,add_comm,one_div] using hv
  have H:=cauchy_window_lower he hD (widthGamma_le hr) (pow_nonneg hL d) W hW hi hw
  rw [heq] at H;exact H
#print axioms response_mass_lower
end
end Flandrin