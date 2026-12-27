module
public import DividedChord

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Wigner.Strip.Interior

def point (a b : ℂ) (v : ℝ) : ℂ := (a+b)/2 + ((b-a)/2) * v

lemma point_mem {V : Set ℂ} (hV : Convex ℝ V) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V)
    {v : ℝ} (hv : v ∈ [[(-1:ℝ),1]]) : point a b v ∈ V := by
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hv
  have he : point a b v = seg a b ((v+1)/2) := by unfold point seg; push_cast; ring
  rw [he]
  apply seg_mem hV ha hb
  rw [uIcc_of_le zero_le_one]
  constructor <;> linarith [hv.1,hv.2]

def weight (v : ℝ) : ℂ := Real.sqrt (1 - v^2)

def correction (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  ∫ v : ℝ in (-1)..1, weight v * dd g x (point a b v)

/-- The continued interior expression for half of the Hilbert transform, in
the fixed-interval variables of bp:continuation. The minus sign uses
(g(u) - g(x))/(x-u) = -dd g x u. -/
def halfHilbert (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  (x - (a+b)/2) * g x - ((b-a)/2)^2 / (Real.pi : ℂ) * correction g a b x

def interiorF (g : ℂ → ℂ) (a b x : ℂ) : ℂ := 1 - deriv (halfHilbert g a b) x

variable {U V : Set ℂ} {g : ℂ → ℂ → ℂ} {a b : ℂ → ℂ}


set_option maxHeartbeats 600000 in
theorem correction_joint (hU : IsOpen U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (ma : MapsTo a U V) (mb : MapsTo b U V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => correction (g p.1) (a p.1) (b p.1) p.2) (U ×ˢ V) := by
  let y (t : ℂ) (v : ℝ) := point (a t) (b t) v
  have hm (t : ℂ) (ht : t ∈ U) (v : ℝ) (hv : v ∈ [[(-1:ℝ),1]]) : y t v ∈ V :=
    point_mem hV (ma ht) (mb ht) hv
  apply joint_interval hU ho (F := fun p v => weight v * dd (g p.1) p.2 (y p.1 v))
  · apply ContinuousOn.mul (show Continuous (fun z : (ℂ × ℂ) × ℝ => weight z.2)
      by unfold weight; fun_prop).continuousOn
    let D := (U ×ˢ V) ×ˢ [[(-1:ℝ),1]]
    let T := D ×ˢ [[(0:ℝ),1]]
    let P := ((ℂ × ℂ) × ℝ) × ℝ
    have ct : ContinuousOn (fun z : P => z.1.1.1) T := by unfold P; fun_prop
    have cx : ContinuousOn (fun z : P => z.1.1.2) T := by unfold P; fun_prop
    have cv : ContinuousOn (fun z : P => (z.1.2:ℂ)) T := by unfold P; fun_prop
    have cs : ContinuousOn (fun z : P => (z.2:ℂ)) T := by unfold P; fun_prop
    have ca := ha.continuousOn.comp ct (fun _ hz => hz.1.1.1)
    have cb := hb.continuousOn.comp ct (fun _ hz => hz.1.1.1)
    have cy : ContinuousOn (fun z : P => y z.1.1.1 z.1.2) T :=
      ((ca.add cb).div_const _).add (((cb.sub ca).div_const _).mul cv)
    refine cont_interval (D := D) (a := 0) (b := 1) (F := fun z s => deriv (g z.1.1) (seg z.1.2 (y z.1.1 z.2) s)) ?_
    exact (analyticOnNhd_deriv_right hg).continuousOn.comp
      (ct.prodMk (cx.add (cs.mul (cy.sub cx)))) fun z hz =>
        ⟨hz.1.1.1, seg_mem hV hz.1.1.2 (hm _ hz.1.1.1 _ hz.1.2) hz.2⟩
  · intro v hv p hp
    have hy : AnalyticOnNhd ℂ (fun t => y t v) U := by
      intro t ht
      unfold y point
      exact ((ha t ht).fun_add (hb t ht) |>.div_const (c := (2:ℂ))).fun_add
        ((((hb t ht).fun_sub (ha t ht)).div_const (c := (2:ℂ))).fun_mul analyticAt_const)
    exact analyticAt_const.fun_mul (joint_dd hU ho hV hg hy (fun t ht => hm t ht v hv) p hp)


theorem halfHilbert_joint (hU : IsOpen U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (ma : MapsTo a U V) (mb : MapsTo b U V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => halfHilbert (g p.1) (a p.1) (b p.1) p.2) (U ×ˢ V) := by
  intro p hp
  have A := (ha _ hp.1).fun_comp (analyticAt_fst (p := p))
  have B := (hb _ hp.1).fun_comp (analyticAt_fst (p := p))
  have M := (A.fun_add B).div_const (c := (2:ℂ))
  have L := (B.fun_sub A).div_const (c := (2:ℂ))
  have C := (L.fun_pow 2).div_const (c := (Real.pi:ℂ))
  exact ((analyticAt_snd.fun_sub M).fun_mul (hg p hp)).fun_sub
    (C.fun_mul (correction_joint hU ho hV hg ha hb ma mb p hp))

theorem interiorF_joint (hU : IsOpen U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (ma : MapsTo a U V) (mb : MapsTo b U V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => interiorF (g p.1) (a p.1) (b p.1) p.2) (U ×ˢ V) := by
  have he := analyticOnNhd_deriv_right (X := fun t => halfHilbert (g t) (a t) (b t))
    (halfHilbert_joint hU ho hV hg ha hb ma mb)
  exact fun p hp => analyticAt_const.fun_sub (he p hp)

#print axioms correction_joint
#print axioms halfHilbert_joint
#print axioms interiorF_joint
end Wigner.Strip.Interior
