module
public import OpposingLowNear

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

def Params.trig (s : Params) : Plane := (Real.cos s.theta,Real.sin s.theta)
def Params.scales (s : Params) : Plane := (s.q,s.rho)
def Params.crit (s : Params) (β z W U : ℝ) :=
  criticalPhase β (s.scales,s.trig,W,z,U)

theorem Params.angles (s : Params) : s.trig ∈ angles :=
  ⟨abs_le.mp (abs_cos_le_one _),abs_le.mp (abs_sin_le_one _)⟩

structure CriticalChart (β a b c d r δ : ℝ) : Prop where
  panel : Panel a b c d r
  base : 0 < β
  near : disk δ ×ˢ (angles ×ˢ boxLarge a b c d r) ⊆ nearSet β

theorem Panel.large (h : Panel a b c d r) :
    region a b c d (1/2) 2 r ⊆ boxLarge a b c d r :=
  Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono h.inside Ioo_subset_Icc_self)

theorem Panel.box (h : Panel a b c d r) : basicBox a b c d ⊆ boxLarge a b c d r :=
  (Set.prod_mono (collar.inside h.margin)
    (Set.prod_mono (collar.inside h.margin) (collar.inside h.margin))).trans h.large

namespace CriticalChart

variable (h : CriticalChart β a b c d r δ)
include h

theorem control {f : ι → Params} (hv : ∀ i, (f i).scales ∈ disk δ) :
    Control (region a b c d (1/2) 2 r) (fun i => phaseFunction ((f i).crit β)) := by
  let F := fun p : (Plane × Plane) × Physical => criticalPhase β (p.1.1,p.1.2,p.2)
  have hk : IsCompact (disk δ ×ˢ angles) :=
    (disk_compact δ).prod (isCompact_Icc.prod isCompact_Icc)
  have hd : ∀ x ∈ (disk δ ×ˢ angles) ×ˢ boxLarge a b c d r, ContDiffAt ℝ ∞ F x := by
    intro x hx
    have hm : (x.1.1,x.1.2,x.2) ∈ critDomain :=
      (h.near (show (x.1.1,x.1.2,x.2) ∈ disk δ ×ˢ (angles ×ˢ boxLarge a b c d r)
        from ⟨hx.1.1,hx.1.2,hx.2⟩)).1
    have hh : ContDiffAt ℝ ∞ (fun y : (Plane × Plane) × Physical => (y.1.1,y.1.2,y.2)) x :=
      by fun_prop
    exact (critical_smooth h.base hm).comp x hh
  exact (sections (v:=fun i => ((f i).scales,(f i).trig))
    (boxLarge_compact _ _ _ _ _) hk hd (fun i => ⟨hv i,(f i).angles⟩)).mono h.panel.large

theorem perturb {s : Params} (hv : s.scales ∈ disk δ) :
    nearAffine a b c d (1/2) 2 (s.crit β) := by
  intro w hw p hp
  let x : Crit := (s.scales,s.trig,w,p)
  have hm : x ∈ nearSet β := h.near ⟨hv,s.angles,h.panel.box ⟨hw,hp⟩⟩
  have hd (i j : Bool) :
      |coord i (coord j (view (s.crit β))) w p + (if i = j then 0 else 1/4)| ≤ 1/16 := by
    have he := (hm.2 i j).le
    unfold entryHessian at he
    rw [← coord_twice h.base hm.1] at he
    exact he
  exact ⟨by simpa using hd true true,by simpa using hd true false,
    by simpa using hd false true,by simpa using hd false false⟩

theorem actual {s : Params} (hv : s.scales ∈ disk δ)
    (hR : 0 < s.R) (hq : 0 < s.q) (hr : 0 < s.rho)
    {w z t : ℝ} (hx : (w,z,t) ∈ basicBox a b c d) :
    phaseCriticalValue β (s.q*z) s.R (s.R*t) (s.R*(s.q^2*s.rho^2*w)) s.theta =
      s.lambda * s.crit β z w t := by
  have hu := (h.panel.margin.trans h.panel.right).trans_le hx.2.2.1
  have hw := (h.panel.margin.trans h.panel.left).trans_le hx.1.1
  have ht := h.panel.box hx
  have hg : angularG t (s.q^2*s.rho^2*w) s.theta = criticalG (s.scales,s.trig,w,z,t) := by
    rw [← mul_pow,angularG_scaled_input (mul_pos hq hr).le hu.le hw.le]
    rfl
  have he : 0 < angularG t (s.q^2*s.rho^2*w) s.theta := by
    rw [hg]
    exact (h.near (show (s.scales,s.trig,w,z,t) ∈ disk δ ×ˢ (angles ×ˢ boxLarge a b c d r)
      from ⟨hv,s.angles,ht⟩)).1.2.2.2
  rw [low_critical_value h.base hR hq (times_pos ht.2.1) hu.le hw.le s.theta he.ne',hg]
  rfl

end CriticalChart

end Flandrin.OpposingTemporal.Stationary.Low
