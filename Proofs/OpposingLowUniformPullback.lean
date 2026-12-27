module
public import OpposingLowUniformMask

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

def pullG (β : ℝ) (x : Coordinates) : Coordinates :=
  (x.1,x.2.1,detG β (core x) x.2.2)

def pullJ (β : ℝ) (x : Coordinates) := (detJ β (core x) x.2.2 : ℂ)

namespace Domain

variable (h : Domain e a b c d r δ μ δ₀ K V)
include h

theorem pullback_smooth {x : Coordinates} (hx : x ∈ arena δ₀ K ×ˢ (basicBox a b c d ×ˢ [[-V,V]])) :
    ContDiffAt ℝ ∞ (pullG (shearB e)) x ∧ ContDiffAt ℝ ∞ (pullJ (shearB e)) x := by
  have hp : ContDiffAt ℝ ∞ core x := by unfold core; fun_prop
  have hv : ContDiffAt ℝ ∞ (fun y : Coordinates => y.2.2) x := by fun_prop
  obtain ⟨_,hg,hj⟩ := smooth_change hp hv (zero_lt_one.trans_le h.band.base)
    (h.cover _ hx.1 _ hx.2.1).1
  exact ⟨by unfold pullG; fun_prop,Complex.ofRealCLM.contDiff.contDiffAt.comp x hj⟩

theorem pullback_control (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : MaskFamily a b c d J)
    (hv : ∀ i, Pars (f i) ∈ arena δ₀ K) :
    Control (basicBox a b c d ×ˢ [[-V,V]]) (fun i => transAmp e j χ (J i) (f i)) := by
  have hc := (basic_compact a b c d).prod (isCompact_uIcc (a:=-V) (b:=V))
  have ha := arena_compact δ₀ K
  have hg := sections hc ha (f:=pullG (shearB e)) (v:=fun i => Pars (f i))
    (fun _ hx => (h.pullback_smooth hx).1) hv
  have hj := sections hc ha (f:=pullJ (shearB e)) (v:=fun i => Pars (f i))
    (fun _ hx => (h.pullback_smooth hx).2) hv
  exact product hj ((h.source_control j hχ hh).comp hg (fun i _ hx => ⟨hv i,hx.1,mem_univ _⟩))

theorem localized_family (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : MaskFamily a b c d J)
    (hv : ∀ i, Pars (f i) ∈ arena δ₀ K) :
    Localized a b c d V (fun i => transAmp e j χ (J i) (f i)) := by
  refine ⟨?_,h.pullback_control j hχ hh hv,?_⟩
  · exact fun i => (h.localized j hχ (hh.member i) hv).smooth i
  · exact fun i => (h.localized j hχ (hh.member i) hv).support i

end Domain

end Flandrin.OpposingTemporal.Stationary.Low
