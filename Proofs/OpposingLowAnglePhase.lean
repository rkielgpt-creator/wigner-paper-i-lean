module
public import OpposingLowAngleBound

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def withAngle (s : Params) (θ : ℝ) : Params := {s with theta := θ}

theorem Shell.angle (hs : Shell δ L s) (θ : ℝ) : Shell δ L (withAngle s θ) :=
  ⟨hs.big,hs.R,hs.q,hs.upper,hs.eta,hs.small,hs.inner,hs.g,hs.rho,hs.rho_le⟩

theorem Scene.angle (hc : Scene s K) (θ : ℝ) : Scene (withAngle s θ) K := hc

theorem angle_pars (s : Params) : Continuous (fun θ => Pars (withAngle s θ)) := by
  simp only [Pars,withAngle,Params.scales,Params.trig]
  fun_prop

theorem angle_phase (hb : 0 < β) (hq : 0 < s.q)
    {x : ℝ × VPoint} (hz : 0 < x.2.1.2.1) :
    ContinuousAt (fun y : ℝ × VPoint => realPhase β (withAngle s y.1) y.2.1 y.2.2) x := by
  unfold realPhase phaseInT angularG Params.time withG withAngle lowRoot lowRad
    Params.freq Params.detune
  fun_prop (disch := positivity)

theorem Domain.joint_g (h : Domain e a b c d r δ μ δ₀ K V) (j : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) :
    Continuous (fun x : ℝ × VPoint => atG e j χ H (withAngle s x.1) x.2.1 x.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.2.1 ∈ basicBox a b c d
  · have hz : 0 < x.2.1.2.1 := lt_of_lt_of_le (by norm_num) hx.2.1.1
    have hp : ContinuousAt (fun y : ℝ × VPoint => (Pars (withAngle s y.1),y.2)) x :=
      ((angle_pars s).comp continuous_fst).continuousAt.prodMk_nhds continuous_snd.continuousAt
    have hm := h.params (hs.angle x.1) (hc.angle x.1)
    have hf := (h.source_smooth j hχ hh (x:=(Pars (withAngle s x.1),x.2)) hm).continuousAt
    exact (hf.comp (f:=fun y : ℝ × VPoint => (Pars (withAngle s y.1),y.2)) hp).mul
      (wave_continuous.continuousAt.comp (angle_phase (zero_lt_one.trans_le h.band.base) hs.q hz))
  · have hi : IsClosed (basicBox a b c d) :=
      isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    apply (continuousAt_const (y:=(0:ℂ))).congr
    have hn : ∀ᶠ y : ℝ × VPoint in 𝓝 x, y.2.1 ∉ basicBox a b c d :=
      (continuous_fst.comp continuous_snd).continuousAt (hi.isOpen_compl.mem_nhds hx)
    filter_upwards [hn] with y hy
    symm
    unfold atG
    apply mul_eq_zero_of_left
    apply source_zero
    exact hh.outside hy _

end Flandrin.OpposingTemporal.Stationary.Low
