module
public import OpposingLowChange

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def critValue (β : ℝ) (s : Params) (p : Physical) :=
  phaseCriticalValue β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta

theorem Domain.chirp (h : Domain e a b c d r δ μ δ₀ K V)
    (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) (p : Physical) :
    (∫ g in (-2:ℝ)..2, atG e j χ H s p g) =
    (∫ v in -V..V, transAmp e j χ H s (p,v)*wave (s.lambda*s.eta^2*v^2)) *
      wave (critValue (shearB e) s p) := by
  rw [← intervalIntegral.integral_mul_const]
  by_cases hp : p ∈ basicBox a b c d
  · rw [h.changed j hχ hh hs hc hp]
    have hb := zero_lt_one.trans_le h.band.base
    have hn : chart s p ∈ reachable (shearB e) V := h.cover _ (h.params hs hc) _ hp
    apply intervalIntegral.integral_congr
    intro v hv
    change detJ (shearB e) (chart s p) v •
      atG e j χ H s p (detG (shearB e) (chart s p) v) =
      ((detJ (shearB e) (chart s p) v : ℂ) *
        source e j χ H (Pars s,p,detG (shearB e) (chart s p) v) *
        wave (s.lambda*s.eta^2*v^2)) * wave (critValue (shearB e) s p)
    rw [atG,realPhase,change_time_eq hs hb hn h.pos hv,phase_split hs hb hn.1 v,
      wave_add,critValue,Complex.real_smul]
    ring
  · have hz (g : ℝ) : source e j χ H (Pars s,p,g) = 0 := by
      apply source_zero
      exact hh.outside hp _
    change (∫ g in (-2:ℝ)..2, source e j χ H (Pars s,p,g)*_) =
      ∫ v in -V..V, (↑(detJ (shearB e) (chart s p) v) *
        source e j χ H (Pars s,p,detG (shearB e) (chart s p) v) * _) * _
    simp only [hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

end Flandrin.OpposingTemporal.Stationary.Low
