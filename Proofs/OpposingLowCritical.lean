module
public import OpposingLowShell
public import WignerOpposingTubeSmallInputDot

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

/-- Critical-value chart of the detuning integral. The variables are
(q,ρ), (cos θ,sin θ), W, z, U. -/
abbrev Physical := ℝ × Plane
abbrev Angled := Plane × Physical
abbrev Crit := Plane × Angled

def criticalG (x : Crit) :=
  x.2.2.2.2/2 + (x.1.1*x.1.2)^2*x.2.2.1/2 +
    x.1.1*x.1.2*Real.sqrt (x.2.2.2.2*x.2.2.1)*x.2.1.1

def criticalPhase (β : ℝ) (x : Crit) :=
  x.2.2.2.1*(1-criticalG x/2) +
    x.1.2^2*x.2.2.2.2*x.2.2.1*x.2.1.2^2/(2*β*x.2.2.2.1*criticalG x)

def critDomain : Set Crit :=
  {x | 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧ 0 < criticalG x}

def shifted (j : Bool) (F : Crit → ℝ) (x : Crit) :=
  fderiv ℝ F x (0,0,0,axis j)

def chartSlice (F : Crit → ℝ) (p θ : Plane) (W : ℝ) (z : Plane) := F (p,θ,W,z)

def affineValue (_w : ℝ) (p : Plane) := p.1*(1-p.2/4)

variable {x : Crit} {β : ℝ}

theorem crit_open : IsOpen critDomain := by
  have hg : Continuous criticalG := by unfold criticalG; fun_prop
  exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Crit => x.2.2.1))).inter
    ((isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Crit => x.2.2.2.1))).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Crit => x.2.2.2.2))).inter
        (isOpen_lt continuous_const hg)))

theorem critical_smooth (hb : 0 < β) (hx : x ∈ critDomain) :
    ContDiffAt ℝ ∞ (criticalPhase β) x := by
  have hu := hx.2.2.1
  have hw := hx.1
  have hz := hx.2.1
  have hg := hx.2.2.2
  have hr := (show ContDiffAt ℝ ∞
    (fun x : Crit => x.2.2.2.2*x.2.2.1) x by fun_prop).sqrt (mul_pos hu hw).ne'
  have hs : ContDiffAt ℝ ∞ criticalG x := by unfold criticalG; fun_prop
  have hd : ContDiffAt ℝ ∞ (fun x : Crit => 2*β*x.2.2.2.1*criticalG x) x := by fun_prop
  have hn : ContDiffAt ℝ ∞ (fun x : Crit => x.1.2^2*x.2.2.2.2*x.2.2.1*x.2.1.2^2) x := by fun_prop
  exact (show ContDiffAt ℝ ∞ (fun x : Crit => x.2.2.2.1*(1-criticalG x/2)) x
    by fun_prop).add (hn.div hd (by positivity))

theorem shifted_smooth {F : Crit → ℝ} (h : ContDiffAt ℝ ∞ F x) (j : Bool) :
    ContDiffAt ℝ ∞ (shifted j F) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem coord_slice {F : Crit → ℝ} (h : ContDiffAt ℝ ∞ F x) (j : Bool) :
    coord j (chartSlice F x.1 x.2.1) x.2.2.1 x.2.2.2 = shifted j F x := by
  let v : Physical := (0,axis j)
  have hm : HasFDerivAt (fun u : Physical => (x.1,x.2.1,u))
      ((0 : Physical →L[ℝ] Plane).prod
        ((0 : Physical →L[ℝ] Plane).prod (ContinuousLinearMap.id ℝ Physical))) x.2.2 :=
    (hasFDerivAt_const (𝕜:=ℝ) x.1 _).prodMk ((hasFDerivAt_const (𝕜:=ℝ) x.2.1 _).prodMk
      (hasFDerivAt_id (𝕜:=ℝ) _))
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp x.2.2 hm
  have he : fderiv ℝ (Function.uncurry (chartSlice F x.1 x.2.1)) x.2.2 = _ := hd.fderiv
  change fderiv ℝ (Function.uncurry (chartSlice F x.1 x.2.1)) x.2.2 v = _
  rw [he]
  rfl

theorem coord_twice (hb : 0 < β) (hx : x ∈ critDomain) (i j : Bool) :
    coord i (coord j (chartSlice (criticalPhase β) x.1 x.2.1)) x.2.2.1 x.2.2.2 =
      shifted i (shifted j (criticalPhase β)) x := by
  have hm : Continuous (fun u : Physical => (x.1,x.2.1,u)) := by fun_prop
  have hf : Function.uncurry (coord j (chartSlice (criticalPhase β) x.1 x.2.1)) =ᶠ[𝓝 x.2.2]
      Function.uncurry (chartSlice (shifted j (criticalPhase β)) x.1 x.2.1) := by
    filter_upwards [hm.continuousAt (crit_open.mem_nhds hx)] with p hp
    exact coord_slice (x:=(x.1,x.2.1,p)) (critical_smooth hb hp) j
  rw [← coord_slice (shifted_smooth (critical_smooth hb hx) j) i]
  exact congrArg (fun L : Physical →L[ℝ] ℝ => L (0,axis i)) hf.fderiv_eq

theorem critical_zero (β : ℝ) (θ : Plane) :
    chartSlice (criticalPhase β) 0 θ = affineValue := by
  funext w p
  simp [chartSlice,criticalPhase,criticalG,affineValue]
  left
  ring

end Flandrin.OpposingTemporal.Stationary.Low
