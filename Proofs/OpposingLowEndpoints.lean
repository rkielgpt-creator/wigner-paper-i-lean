module
public import OpposingLowResonance

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

theorem smooth_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {p : E → Core} {v : E → ℝ} (hp : ContDiffAt ℝ ∞ p x)
    (hv : ContDiffAt ℝ ∞ v x) (hb : 0 < β) (h : goodCore (p x)) :
    ContDiffAt ℝ ∞ (fun y => detTime β (p y) (v y)) x ∧
    ContDiffAt ℝ ∞ (fun y => detG β (p y) (v y)) x ∧
    ContDiffAt ℝ ∞ (fun y => detJ β (p y) (v y)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => dilation β (p y)) x :=
    (smooth_dilation hb h).1.comp x hp
  have hs : ContDiffAt ℝ ∞ (fun y => displacement (p y)) x :=
    (smooth_displacement h).comp x hp
  have hu : ContDiffAt ℝ ∞ (fun y => offset β (p y) (v y)) x := (hd.mul hv).sub hs
  have ht : ContDiffAt ℝ ∞ (fun y => detTime β (p y) (v y)) x := by
    unfold detTime Q N
    fun_prop
  have hz : 0 < Z (p x) := h.2.1
  have he : ContDiffAt ℝ ∞ (fun y => offset β (p y) (v y) +
      Q (p y)*N (p y)*offset β (p y) (v y)^2/4-β*edge (p y)*Z (p y)^2) x := by
    unfold Q N edge Z
    fun_prop
  have hg (a : ℝ) : ContDiffAt ℝ ∞ (fun y => a*β*Z (p y)) x := by unfold Z; fun_prop
  exact ⟨ht,he.div (hg 2) (by positivity),(hd.mul ht).div (hg 4) (by positivity)⟩

def reachable (β V : ℝ) := {x : Core | goodCore x ∧ 0 < detTime β x (-V) ∧
  detG β x (-V) < -2 ∧ 2 < detG β x V}

theorem reachable_open (hb : 0 < β) (V : ℝ) : IsOpen (reachable β V) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h (v : ℝ) := smooth_change (x:=x) contDiffAt_id
    (contDiffAt_const (c:=v)) hb hx.1
  filter_upwards [good_open.mem_nhds hx.1,(h (-V)).1.continuousAt.eventually (lt_mem_nhds hx.2.1),
    (h (-V)).2.1.continuousAt.eventually (gt_mem_nhds hx.2.2.1),
    (h V).2.1.continuousAt.eventually (lt_mem_nhds hx.2.2.2)] with y hy h₁ h₂ h₃
  exact ⟨hy,h₁,h₂,h₃⟩

def auxBox (K : ℝ) : Set Aux :=
  (Icc (0:ℝ) K ×ˢ Icc (0:ℝ) 1) ×ˢ ((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/8)) ×ˢ angles)

theorem aux_compact (K : ℝ) : IsCompact (auxBox K) :=
  (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

theorem Panel.core_zero (h : Panel a b c d r) {y : Aux × Physical}
    (hy : y ∈ auxBox K ×ˢ basicBox a b c d) : goodCore (0,y) := by
  have hw : 0 < y.2.1 := (h.margin.trans h.left).trans_le hy.2.1.1
  have hu : 0 < y.2.2.2 := (h.margin.trans h.right).trans_le hy.2.2.2.1
  exact ⟨hw, times_pos (h.box hy.2).2.1,hu,by simp [polarPoint,criticalG,hu]⟩

def forwardSlope (β : ℝ) (x : Core) := dilation β x/(2*β*Z x)
def coverLength (β : ℝ) (x : Core) := (3+|detG β x 0|)/forwardSlope β x

theorem forward_pos {x : Core} (hb : 0 < β) (h : goodCore x) :
    0 < forwardSlope β x :=
  div_pos (smooth_dilation hb h).2 (mul_pos (mul_pos (by norm_num) hb) h.2.1)

theorem cover_cont {x : Core} (hb : 0 < β) (h : goodCore x) :
    ContinuousAt (coverLength β) x := by
  have ha := (smooth_change (x:=x) contDiffAt_id (contDiffAt_const (c:=0)) hb h).2.1
  have hz : 0 < Z x := h.2.1
  have hn : ContinuousAt (forwardSlope β) x :=
    (smooth_dilation hb h).1.continuousAt.div
      (by unfold Z; fun_prop) (by positivity)
  exact (continuousAt_const.add ha.continuousAt.abs).div hn (forward_pos hb h).ne'

theorem cover_zero {y : Aux × Physical} {V : ℝ} (hb : 0 < β) (h : goodCore (0,y))
    (hv : coverLength β (0,y) ≤ V) : ((0:Size),y) ∈ reachable β V := by
  have ht : 0 < detTime β (0,y) (-V) := by simp [detTime,Q]
  have he (v : ℝ) : detG β (0,y) v =
      forwardSlope β (0,y)*v + detG β (0,y) 0 := by
    simp [detG,forwardSlope,Q,offset]
    ring
  have hn := (div_le_iff₀ (forward_pos hb h)).mp hv
  refine ⟨h,ht,?_,?_⟩
  · rw [he (-V)]
    linarith [le_abs_self (detG β (0,y) 0)]
  · rw [he V]
    linarith [neg_le_abs (detG β (0,y) 0)]

theorem Panel.reachable (h : Panel a b c d r) (hb : 0 < β) (K : ℝ) :
    ∃ δ V, 0 < δ ∧ 0 < V ∧ Metric.closedBall (0:Size) δ ×ˢ
      (auxBox K ×ˢ basicBox a b c d) ⊆ Low.reachable β V := by
  have hk : IsCompact (auxBox K ×ˢ basicBox a b c d) :=
    (aux_compact K).prod (isCompact_Icc.prod (box.compact _ _ _ _))
  have hc : ContinuousOn (fun y => coverLength β (0,y)) (auxBox K ×ˢ basicBox a b c d) :=
    fun y hy => ((cover_cont hb (h.core_zero hy)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  let V := |C|+1
  have hV : 0 < V := by unfold V; positivity
  have hu : ({(0:Size)} : Set Size) ×ˢ (auxBox K ×ˢ basicBox a b c d) ⊆ Low.reachable β V := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    have he : u = 0 := mem_singleton_iff.mp hu
    subst u
    apply cover_zero hb (h.core_zero hy)
    exact (le_abs_self _).trans ((hC y hy).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨u,v,h₁,_,h₀,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk (reachable_open hb V) hu
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (h₁.mem_nhds (h₀ (mem_singleton _)))
  exact ⟨δ/2,V,half_pos hδ,hV,fun _ hx => huv ⟨hd (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx.1).trans_lt (half_lt_self hδ))),hv hx.2⟩⟩

end Flandrin.OpposingTemporal.Stationary.Low
