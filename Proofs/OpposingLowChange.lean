module
public import OpposingLowTransform

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

theorem band_integral {l r : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hz : ∀ g ∉ gBand, f g = 0) (hl : l < -2) (hr : 2 < r) :
    (∫ g in l..r, f g) = ∫ g in (-2:ℝ)..2, f g := by
  have hn : ∫ g in l..(-2), f g = 0 := by
    rw [← intervalIntegral.integral_zero (a:=l) (b:=-2)]
    apply intervalIntegral.integral_congr_Ioo_of_le hl.le
    intro g hg
    exact hz g (fun h => (not_lt_of_ge (abs_le.mp h.2).1) hg.2)
  have hp : ∫ g in (2:ℝ)..r, f g = 0 := by
    rw [← intervalIntegral.integral_zero (a:=2) (b:=r)]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro g hg
    exact hz g (fun h => (not_lt_of_ge (abs_le.mp h.2).2) hg.1)
  have h (a b : ℝ) := hf.intervalIntegrable a b (μ:=volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h l 2) (h 2 r),
    ← intervalIntegral.integral_add_adjacent_intervals (h l (-2)) (h (-2) 2),hn,hp,
    zero_add,add_zero]

def realPhase (β : ℝ) (s : Params) (p : Physical) (g : ℝ) :=
  phaseInT β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta
    ((withG s g).time β p.2.1)

def atG (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (s : Params) (p : Physical) (g : ℝ) :=
  source e j χ H (Pars s,p,g)*wave (realPhase (shearB e) s p g)

theorem realPhase_cont (β : ℝ) (s : Params) (p : Physical) :
    Continuous (realPhase β s p) := by
  unfold realPhase phaseInT Params.time withG lowRoot lowRad Params.freq Params.detune
  fun_prop

theorem Domain.changed (h : Domain e a b c d r δ μ δ₀ K V)
    (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) (hp : p ∈ basicBox a b c d) :
    (∫ g in (-2:ℝ)..2, atG e j χ H s p g) =
    ∫ v in -V..V, detJ (shearB e) (chart s p) v •
      atG e j χ H s p (detG (shearB e) (chart s p) v) := by
  have ha := h.params hs hc
  have hf : Continuous (atG e j χ H s p) := by
    apply Continuous.mul _ (wave_continuous.comp (realPhase_cont _ _ _))
    apply continuous_iff_continuousAt.mpr
    intro g
    have hm : ContinuousAt (fun t : ℝ => (Pars s,p,t)) g := by fun_prop
    exact (h.source_smooth j hχ hh (x:=(Pars s,p,g)) ha).continuousAt.comp (f:=fun t : ℝ => (Pars s,p,t)) hm
  have hz (g : ℝ) (hg : g ∉ gBand) : atG e j χ H s p g = 0 := by
    unfold atG
    apply mul_eq_zero_of_left
    apply source_zero
    exact hh.band _ _ hg
  have he := (h.cover _ ha _ hp).2.2
  exact (band_integral hf hz he.1 he.2).symm.trans
    (intervalIntegral.integral_deriv_smul_comp
      (fun v _ => det_deriv (shearB e) (chart s p) v)
      (detJ_cont _ _).continuousOn hf).symm

end Flandrin.OpposingTemporal.Stationary.Low
