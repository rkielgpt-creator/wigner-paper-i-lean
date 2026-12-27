module
public import OpposingLowEndpoints

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β a b c d δ r L V : ℝ} {s : Params} {p : Physical}

def chart (s : Params) (p : Physical) := atCore (Pars s) p
def withG (s : Params) (g : ℝ) := {s with g := g}

theorem geom_eq (hq : 0 < s.q) (hr : 0 < s.rho) (hu : 0 ≤ p.2.2) (hw : 0 ≤ p.1) :
    angularG p.2.2 (s.q^2*s.rho^2*p.1) s.theta = geom (chart s p) := by
  rw [← mul_pow,angularG_scaled_input (mul_pos hq hr).le hu hw]
  rfl

theorem change_time_pos (hs : Shell δ L s) (hb : 0 < β) (h : chart s p ∈ reachable β V)
    (hV : 0 < V) {v : ℝ} (hv : v ∈ [[-V,V]]) : 0 < detTime β (chart s p) v := by
  rw [uIcc_of_le (by linarith)] at hv
  have hd := (smooth_dilation hb h.1).2
  apply h.2.1.trans_le
  unfold detTime offset
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hv.1 hd.le) le_rfl) (mul_pos hs.q hs.eta).le)

theorem change_time_sq (hs : Shell δ L s) (hb : 0 < β) (h : goodCore (chart s p)) (v : ℝ) :
    detTime β (chart s p) v ^2/4 =
    lowRad β ((s.q,s.eta*detG β (chart s p) v),p.2.1) := by
  have he := hs.eta
  have hz : 0 < p.2.1 := h.2.1
  let D := offset β (chart s p) v
  change (2+s.q*s.eta*D)^2/4 =
    1+β*s.q^2*p.2.1^2+2*β*s.q*p.2.1*(s.eta*((D+s.q*s.eta*D^2/4 -
      β*(s.q/s.eta)*p.2.1^2)/(2*β*p.2.1)))
  field_simp
  ring

theorem change_time_eq (hs : Shell δ L s) (hb : 0 < β) (h : chart s p ∈ reachable β V)
    (hV : 0 < V) {v : ℝ} (hv : v ∈ [[-V,V]]) :
    (withG s (detG β (chart s p) v)).time β p.2.1 = detTime β (chart s p) v := by
  have ht := change_time_pos hs hb h hV hv
  change 2*√(lowRad β ((s.q,s.eta*detG β (chart s p) v),p.2.1)) = _
  rw [← change_time_sq hs hb h.1,show detTime β (chart s p) v ^2/4 =
    (detTime β (chart s p) v /2)^2 by ring,Real.sqrt_sq (by positivity)]
  ring

theorem critical_time_eq (hs : Shell δ L s) (h : goodCore (chart s p)) :
    criticalT (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta =
      2 - s.q*s.eta*displacement (chart s p) := by
  have hR := zero_lt_one.trans_le hs.R
  have hu : 0 < p.2.2 := h.2.2.1
  have hw : 0 < p.1 := h.1
  have he := hs.eta
  have hg : 0 < geom (chart s p) := h.2.2.2
  have hg' : geom (chart s p) =
      p.2.2/2 + (s.q*s.rho)^2*p.1/2+s.q*s.rho*√(p.2.2*p.1)*Real.cos s.theta := rfl
  unfold criticalT
  rw [angularG_scale hR.le hu.le (by positivity),geom_eq hs.q hs.rho hu.le hw.le]
  change _ = 2-s.q*s.eta*(2*(s.rho/s.eta)*(s.q*s.rho*p.1+
    √(p.2.2*p.1)*Real.cos s.theta)/geom (chart s p))
  field_simp
  rw [hg']
  ring

theorem phase_split (hs : Shell δ L s) (hb : 0 < β) (h : goodCore (chart s p)) (v : ℝ) :
    phaseInT β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta
      (detTime β (chart s p) v) =
    phaseCriticalValue β (s.q*p.2.1) s.R (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta +
      s.lambda*s.eta^2*v^2 := by
  have hR := zero_lt_one.trans_le hs.R
  have hu : 0 < p.2.2 := h.2.2.1
  have hw : 0 < p.1 := h.1
  have hz : 0 < p.2.1 := h.2.1
  have hq := hs.q
  have hg : 0 < geom (chart s p) := h.2.2.2
  have hg' : angularG (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta =
      s.R*geom (chart s p) := by
    rw [angularG_scale hR.le hu.le (by positivity),geom_eq hs.q hs.rho hu.le hw.le]
  have hn : angularG (s.R*p.2.2) (s.R*(s.q^2*s.rho^2*p.1)) s.theta ≠ 0 :=
    hg'.trans_ne (mul_pos hR hg).ne'
  rw [phaseInT_complete_square hb.ne' (mul_pos hq hz).ne' (by positivity)
    (by positivity) _ _ _ hn,hg',critical_time_eq hs h]
  congr 1
  have ht : detTime β (chart s p) v - (2-s.q*s.eta*displacement (chart s p)) =
      s.q*s.eta*dilation β (chart s p)*v := by
    change 2+s.q*s.eta*(dilation β (chart s p)*v-displacement (chart s p))-_ = _
    ring
  have hd : dilation β (chart s p)^2 = 8*β*p.2.1/geom (chart s p) :=
    Real.sq_sqrt (by change 0 ≤ 8*β*p.2.1/geom (chart s p); positivity)
  rw [ht,mul_pow,mul_pow,hd,Params.lambda]
  field_simp

end Flandrin.OpposingTemporal.Stationary.Low
