module
public import OpposingLowTimeIdentity

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {s : Params} {p : Physical} {L V : ℝ}

theorem Valid.phase_in_time (h : Valid δ s) (hb : Band β δ μ)
    (hz : p.2.1 ∈ times) (hu : 0 ≤ p.2.2) (hw : 0 ≤ p.1) :
    s.lambda * s.phase β p.2.1 p.1 p.2.2 =
      phaseInT β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta
        (s.time β p.2.1) := by
  have hR := zero_lt_one.trans_le h.radius
  have hq := h.qpos
  have hr := h.radial
  obtain ⟨ha,hc⟩ := h.time_coefficients hb hz
  unfold Params.phase Params.lambda
  rw [ha,hc,phaseInT,angularG_scale hR.le hu (by positivity),← mul_pow,
    angularG_scaled_input (mul_pos hq hr).le hu hw]
  have hd := h.detuning hb hz
  unfold alpha beta
  rw [← hd]
  unfold gamma
  have hz' := times_pos hz
  have hβ := zero_lt_one.trans_le hb.base
  field_simp
  ring

theorem Shell.within {g : ℝ} (h : Shell δ L s) (hg : |g| ∈ Icc (1/2:ℝ) 2) :
    Shell δ L (withG s g) :=
  ⟨h.big,h.R,h.q,h.upper,h.eta,h.small,h.inner,hg,h.rho,h.rho_le⟩

theorem split_in_chart {δ₀ : ℝ} (hs : Shell δ₀ L s) (hb : Band β δ μ)
    (hd : 2*δ₀ ≤ δ) (hz : p.2.1 ∈ times) (h : chart s p ∈ reachable β V)
    (hV : 0 < V) {v : ℝ} (hv : v ∈ [[-V,V]])
    (hg : |detG β (chart s p) v| ∈ Icc (1/2:ℝ) 2) :
    let g := detG β (chart s p) v
    s.lambda * (withG s g).phase β p.2.1 p.1 p.2.2 =
      phaseCriticalValue β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta +
        s.lambda*s.eta^2*v^2 := by
  have ha := ((hs.within hg).valid (by linarith [hb.small])).mono hd
  have hu : 0 ≤ p.2.2 := h.1.2.2.1.le
  have hw : 0 ≤ p.1 := h.1.1.le
  have he := ha.phase_in_time (p:=p) hb hz hu hw
  rw [change_time_eq hs (zero_lt_one.trans_le hb.base) h hV hv] at he
  exact he.trans (phase_split hs (zero_lt_one.trans_le hb.base) h.1 v)

end Flandrin.OpposingTemporal.Stationary.Low
