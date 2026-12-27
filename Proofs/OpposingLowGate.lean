module
public import OpposingLowAttach

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

def refTime (β : ℝ) (x : Coordinates) :=
  Wigner.Opposing.Tube.center β (x.1.1.1.1*x.2.1.2.1)

/-- Signed normalized detuning (t−T₀)/(qη), regular even at qη = 0. -/
def gap (β : ℝ) (x : Coordinates) :=
  8*β*x.2.1.2.1*x.2.2/(weightTime β (weightArg x) + refTime β x)

theorem Domain.gap_regular (h : Domain e a b c d r δ μ δ₀ K V)
    {x : Coordinates} (hx : x ∈ arena δ₀ K ×ˢ maskBox a b c d) :
    ContDiffAt ℝ ∞ (gap (shearB e)) x ∧ gap (shearB e) x ≠ 0 := by
  have hb := h.band.base
  have ht : ContDiffAt ℝ ∞ weightArg x := by unfold weightArg; fun_prop
  have hw := weight_time_smooth h.band (h.args hx.1 hx.2.1 hx.2.2).1
  have hd : ContDiffAt ℝ ∞
      (fun y : Coordinates => 1+shearB e*(y.1.1.1.1*y.2.1.2.1)^2) x := by fun_prop
  have hm := hd.sqrt (show 1+shearB e*(x.1.1.1.1*x.2.1.2.1)^2 ≠ 0 by positivity)
  have ht₀ : ContDiffAt ℝ ∞ (refTime (shearB e)) x :=
    (contDiffAt_const (c:=(2:ℝ))).mul hm
  have hp : 0 < weightTime (shearB e) (weightArg x) := hw.2.1
  have hv : 0 < refTime (shearB e) x := by unfold refTime Wigner.Opposing.Tube.center; positivity
  have hz : 0 < x.2.1.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le hx.2.1.2.1.1
  have hg : x.2.2 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hx.2.2.1)
  have hn : ContDiffAt ℝ ∞ (fun y : Coordinates => 8*shearB e*y.2.1.2.1*y.2.2) x := by fun_prop
  exact ⟨hn.div ((hw.1.comp x ht).add ht₀) (add_pos hp hv).ne',by unfold gap; positivity⟩

abbrev Lift := ℝ × Inputs
abbrev LiftPoint := Lift × VPoint

def unpack (x : LiftPoint) : Coordinates := (x.1.2,x.2)
def strip (β : ℝ) (x : LiftPoint) := gap β (unpack x)
def zBase (x : LiftPoint) := x.2.1.2.1

def profile (β c₀ : ℝ) (ζ : ℝ → ℂ) (E : Plane → ℂ) (x : LiftPoint) :=
  exterior ζ (x.1.2.2.2.1.1,zBase x) *
    exterior ζ (x.1.1,strip β x) *
    ζ (x.1.2.1.2*strip β x/(c₀*zBase x)) *
    E (x.2.1.2.2,x.1.2.1.1.2^2*x.2.1.1)

theorem Domain.profile_smooth (h : Domain e a b c d r δ μ δ₀ K V)
    (hζ : Gate ζ) (hE : ContDiff ℝ ∞ E) (hc : 0 < c₀)
    {x : LiftPoint} (hx : x ∈ (Icc (0:ℝ) L ×ˢ arena δ₀ K) ×ˢ maskBox a b c d) :
    ContDiffAt ℝ ∞ (profile (shearB e) c₀ ζ E) x := by
  have hg := h.gap_regular (x:=unpack x) ⟨hx.1.2,hx.2⟩
  have hm : ContDiffAt ℝ ∞ unpack x := by unfold unpack; fun_prop
  have hd : ContDiffAt ℝ ∞ (strip (shearB e)) x := hg.1.comp x hm
  have hz : 0 < zBase x := (by norm_num : (0:ℝ) < 1/2).trans_le hx.2.1.2.1.1
  have hz' : ContDiffAt ℝ ∞ zBase x := by unfold zBase; fun_prop
  have h₁ : ContDiffAt ℝ ∞ (fun y : LiftPoint => (y.1.2.2.2.1.1,zBase y)) x := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun y : LiftPoint => (y.1.1,strip (shearB e) y)) x := by fun_prop
  have h₃ : ContDiffAt ℝ ∞
      (fun y : LiftPoint => y.1.2.1.2*strip (shearB e) y/(c₀*zBase y)) x := by
    fun_prop (disch := positivity)
  have h₄ : ContDiffAt ℝ ∞
      (fun y : LiftPoint => (y.2.1.2.2,y.1.2.1.1.2^2*y.2.1.1)) x := by fun_prop
  exact ((((hζ.exterior_smooth (x:=(x.1.2.2.2.1.1,zBase x)) hz.ne').comp x h₁).mul
    ((hζ.exterior_smooth (x:=(x.1.1,strip (shearB e) x)) hg.2).comp x h₂)).mul
    (hζ.smooth.contDiffAt.comp x h₃)).mul (hE.contDiffAt.comp x h₄)

end Flandrin.OpposingTemporal.Stationary.Low
