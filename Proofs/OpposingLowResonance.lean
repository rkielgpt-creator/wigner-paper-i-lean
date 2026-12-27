module
public import OpposingLowDetuning

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

/-- The three small parameters are (q,ρ),η. The other six are
(q/η,ρ/η), (σ/q,σ/η), and (cos θ,sin θ). Keeping these ratios as
separate compact coordinates removes all small divisors from g(v). -/
abbrev Size := Plane × ℝ
abbrev Aux := Plane × Plane × Plane
abbrev Inputs := Size × Aux
abbrev Core := Size × Aux × Physical
abbrev Coordinates := Inputs × VPoint

def Pars (s : Params) : Inputs :=
  ((s.scales,s.eta),(s.q/s.eta,s.rho/s.eta),((1/s.R)/s.q,(1/s.R)/s.eta),s.trig)

def core (x : Coordinates) : Core := (x.1.1,x.1.2,x.2.1)
def atCore (u : Inputs) (p : Physical) : Core := (u.1,u.2,p)
def polarPoint (x : Core) : Crit := (x.1.1,x.2.1.2.2,x.2.2)
def geom (x : Core) := criticalG (polarPoint x)
def Z (x : Core) := x.2.2.2.1
def U (x : Core) := x.2.2.2.2
def W (x : Core) := x.2.2.1
def Q (x : Core) := x.1.1.1
def P (x : Core) := x.1.1.2
def N (x : Core) := x.1.2
def edge (x : Core) := x.2.1.1.1
def ratio (x : Core) := x.2.1.1.2
def cosine (x : Core) := x.2.1.2.2.1

def dilation (β : ℝ) (x : Core) := √(8*β*Z x/geom x)
def displacement (x : Core) :=
  2*ratio x*(Q x*P x*W x + √(U x*W x)*cosine x)/geom x
def offset (β : ℝ) (x : Core) (v : ℝ) := dilation β x*v - displacement x
def detTime (β : ℝ) (x : Core) (v : ℝ) := 2 + Q x*N x*offset β x v
def detG (β : ℝ) (x : Core) (v : ℝ) :=
  (offset β x v + Q x*N x*(offset β x v)^2/4 - β*edge x*(Z x)^2)/(2*β*Z x)
def detJ (β : ℝ) (x : Core) (v : ℝ) :=
  dilation β x*detTime β x v/(4*β*Z x)

theorem det_deriv (β : ℝ) (x : Core) (v : ℝ) :
    HasDerivAt (detG β x) (detJ β x v) v := by
  have hd : HasDerivAt (offset β x) (dilation β x) v := by
    have he := ((hasDerivAt_id' v).const_mul (dilation β x)).sub_const (displacement x)
    rw [mul_one] at he
    exact he
  have he := ((hd.add (((hd.fun_pow 2).const_mul (Q x*N x)).div_const 4)).sub_const
    (β*edge x*(Z x)^2)).div_const (2*β*Z x)
  convert he using 1
  · rfl
  · unfold detJ detTime
    simp [div_eq_mul_inv]
    ring

theorem detJ_cont (β : ℝ) (x : Core) : Continuous (detJ β x) := by
  unfold detJ detTime offset
  fun_prop

def goodCore (x : Core) := polarPoint x ∈ critDomain

variable {x : Core} {β : ℝ}

theorem good_open : IsOpen {x | goodCore x} :=
  crit_open.preimage (by unfold polarPoint; fun_prop : Continuous polarPoint)

theorem smooth_geom (h : goodCore x) : ContDiffAt ℝ ∞ geom x := by
  have hu : 0 < U x := h.2.2.1
  have hw : 0 < W x := h.1
  have hr : ContDiffAt ℝ ∞ (fun y => √(U y*W y)) x :=
    (show ContDiffAt ℝ ∞ (fun y => U y*W y) x by unfold U W; fun_prop).sqrt (mul_pos hu hw).ne'
  change ContDiffAt ℝ ∞ (fun y => U y/2+(Q y*P y)^2*W y/2+Q y*P y*√(U y*W y)*cosine y) x
  unfold U W Q P cosine at *
  fun_prop

theorem smooth_dilation (hb : 0 < β) (h : goodCore x) :
    ContDiffAt ℝ ∞ (dilation β) x ∧ 0 < dilation β x := by
  have hz : 0 < Z x := h.2.1
  have hg : 0 < geom x := h.2.2.2
  have ha : ContDiffAt ℝ ∞ (fun y => 8*β*Z y) x := by unfold Z; fun_prop
  exact ⟨(ha.div (smooth_geom h) hg.ne').sqrt (by change 8*β*Z x/geom x ≠ 0; positivity),
    sqrt_pos.mpr (by positivity)⟩

theorem smooth_displacement (h : goodCore x) : ContDiffAt ℝ ∞ displacement x := by
  have hu : 0 < U x := h.2.2.1
  have hw : 0 < W x := h.1
  have hr : ContDiffAt ℝ ∞ (fun y => √(U y*W y)) x :=
    (show ContDiffAt ℝ ∞ (fun y => U y*W y) x by unfold U W; fun_prop).sqrt (mul_pos hu hw).ne'
  have hf : ContDiffAt ℝ ∞
      (fun y => 2*ratio y*(Q y*P y*W y + √(U y*W y)*cosine y)) x := by
    unfold U W at hr
    unfold ratio Q P W U cosine
    fun_prop
  exact hf.div (smooth_geom h) h.2.2.2.ne'

end Flandrin.OpposingTemporal.Stationary.Low
