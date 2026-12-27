module
public import OvalSegmentMean
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! Uniqueness on overlaps of complexified analytic chord charts. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology Metric

theorem holomorphic_eqOn_of_real_interval {U : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) (hab : a < b)
    (hsub : ∀ x ∈ Ioo a b, (x:ℂ) ∈ U)
    (he : ∀ x ∈ Ioo a b, f (x:ℂ) = g (x:ℂ)) : EqOn f g U := by
  let x := (a+b)/2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  have hE : ∀ᶠ y : ℝ in 𝓝[≠] x, y ∈ Ioo a b :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU (hsub x hx)
    (ht.frequently (hE.mono (fun y hy => he y hy)).frequently)

theorem holomorphic_eqOn_of_real_rectangle {U V : Set ℂ} {a b c d : ℝ} {f g : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (hU : IsPreconnected U) (hV : IsPreconnected V) (hab : a < b) (hcd : c < d)
    (hu : ∀ x ∈ Ioo a b, (x:ℂ) ∈ U) (hv : ∀ y ∈ Ioo c d, (y:ℂ) ∈ V)
    (he : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, f (x,y) = g (x,y)) :
    EqOn f g (U ×ˢ V) := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have k (j : ℂ × ℂ → ℂ) (hj : AnalyticOnNhd ℂ j (U ×ˢ V))
      (x : ℂ) (hx : x ∈ U) : AnalyticOnNhd ℂ (fun y => j (x,y)) V :=
    fun y hy => (hj (x,y) ⟨hx,hy⟩).fun_comp (f := fun v => (x,v)) (analyticAt_const.prod analyticAt_id)
  have k' (j : ℂ × ℂ → ℂ) (hj : AnalyticOnNhd ℂ j (U ×ˢ V)) :
      AnalyticOnNhd ℂ (fun x => j (x,t)) U :=
    fun x hx => (hj (x,t) ⟨hx,ht⟩).fun_comp (f := fun u => (u,t)) (analyticAt_id.prod analyticAt_const)
  apply holomorphic_eqOn_of_real_interval (k' f hf) (k' g hg) hU hab hu _ hs
  intro x hx
  exact holomorphic_eqOn_of_real_interval (k f hf x (hu x hx)) (k g hg x (hu x hx))
    hV hcd hv (he x hx) ht

#print axioms holomorphic_eqOn_of_real_rectangle

private theorem real_interval_on_ball_overlap {a b L U r s : ℝ}
    (hL : L < U) (ha : a ∈ Icc L U) (hb : b ∈ Icc L U) (hr : 0 < r) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ ball (a:ℂ) r ∩ ball (b:ℂ) s) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Ioo L U ∧
      ∀ x ∈ Ioo c d, (x:ℂ) ∈ ball (a:ℂ) r ∩ ball (b:ℂ) s := by
  have hra : |z.re-a| < r := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (z-(a:ℂ))).trans_lt (by simpa [mem_ball,dist_eq_norm] using hz.1)
  have hsb : |z.re-b| < s := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (z-(b:ℂ))).trans_lt (by simpa [mem_ball,dist_eq_norm] using hz.2)
  rw [abs_lt] at hra hsb
  let c := max L (max (a-r) (b-s))
  let d := min U (min (a+r) (b+s))
  have hCD : c < d := by
    dsimp [c,d]
    simp only [max_lt_iff,lt_min_iff]
    rcases ha with ⟨haL,haU⟩
    rcases hb with ⟨hbL,hbU⟩
    exact ⟨⟨hL,by linarith [haU],by linarith [hbU]⟩,
      ⟨by linarith [haL],by linarith,by linarith [hsb.1,hra.2]⟩,
      ⟨by linarith [hbL],by linarith [hra.1,hsb.2],by linarith⟩⟩
  have hLc : L ≤ c := le_max_left _ _
  have hdU : d ≤ U := min_le_left _ _
  refine ⟨c,d,hCD,fun x hx => ⟨hLc.trans_lt hx.1,hx.2.trans_le hdU⟩,fun x hx => ?_⟩
  have hac : a-r ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hbc : b-s ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hda : d ≤ a+r := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : d ≤ b+s := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · rw [mem_ball,dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hac.trans_lt hx.1],by linarith [hx.2.trans_le hda]⟩
  · rw [mem_ball,dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hbc.trans_lt hx.1],by linarith [hx.2.trans_le hdb]⟩

/-- Normalized chart centered on the real angle and the closed projection interval. -/
structure NormalizedChordPatch (C : ℝ → ℝ → ℂ) where
  angle : ℝ
  position : ℝ
  position_mem : position ∈ Icc (-1:ℝ) 1
  angleRadius : ℝ
  positionRadius : ℝ
  angle_pos : 0 < angleRadius
  position_pos : 0 < positionRadius
  value : ℂ × ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value
    (ball (angle:ℂ) angleRadius ×ˢ ball (position:ℂ) positionRadius)
  agrees : ∀ (t x : ℝ), x ∈ Ioo (-1:ℝ) 1 →
    ((t:ℂ),(x:ℂ)) ∈ ball (angle:ℂ) angleRadius ×ˢ ball (position:ℂ) positionRadius →
      value (t,x) = C t x

def NormalizedChordPatch.domain {C : ℝ → ℝ → ℂ} (i : NormalizedChordPatch C) : Set (ℂ × ℂ) :=
  ball (i.angle:ℂ) i.angleRadius ×ˢ ball (i.position:ℂ) i.positionRadius

theorem NormalizedChordPatch.overlap {C : ℝ → ℝ → ℂ} (i j : NormalizedChordPatch C) :
    EqOn i.value j.value (i.domain ∩ j.domain) := by
  rintro ⟨z,w⟩ ⟨hi,hj⟩
  let U := ball (i.angle:ℂ) i.angleRadius ∩ ball (j.angle:ℂ) j.angleRadius
  let V := ball (i.position:ℂ) i.positionRadius ∩ ball (j.position:ℂ) j.positionRadius
  have hn : (z,w) ∈ U ×ˢ V := ⟨⟨hi.1,hj.1⟩,⟨hi.2,hj.2⟩⟩
  obtain ⟨a,b,hab,_,hu⟩ := real_interval_on_ball_overlap
    (show min i.angle j.angle - 1 < max i.angle j.angle + 1 by
      linarith [min_le_left i.angle j.angle,le_max_left i.angle j.angle])
    (show i.angle ∈ Icc (min i.angle j.angle-1) (max i.angle j.angle+1) from
      ⟨by linarith [min_le_left i.angle j.angle],by linarith [le_max_left i.angle j.angle]⟩)
    (show j.angle ∈ Icc (min i.angle j.angle-1) (max i.angle j.angle+1) from
      ⟨by linarith [min_le_right i.angle j.angle],by linarith [le_max_right i.angle j.angle]⟩)
    i.angle_pos j.angle_pos hn.1
  obtain ⟨c,d,hcd,hclip,hv⟩ := real_interval_on_ball_overlap (by norm_num : (-1:ℝ)<1)
    i.position_mem j.position_mem i.position_pos j.position_pos hn.2
  have hUa : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hVa : IsPreconnected V := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  apply holomorphic_eqOn_of_real_rectangle
    (i.analytic.mono (show U ×ˢ V ⊆ i.domain from fun _ hp => ⟨hp.1.1,hp.2.1⟩))
    (j.analytic.mono (show U ×ˢ V ⊆ j.domain from fun _ hp => ⟨hp.1.2,hp.2.2⟩)) hUa hVa hab hcd hu hv _ hn
  intro x hx y hy
  exact (i.agrees x y (hclip hy) ⟨(hu x hx).1,(hv y hy).1⟩).trans
    (j.agrees x y (hclip hy) ⟨(hu x hx).2,(hv y hy).2⟩).symm

#print axioms NormalizedChordPatch.overlap
end Wigner.Oval


namespace Wigner.Oval
open Set Filter Topology Metric

def normalizedPatchUnion (C : ℝ → ℝ → ℂ) : Set (ℂ × ℂ) :=
  ⋃ i : NormalizedChordPatch C, i.domain

def gluedChordFactor (C : ℝ → ℝ → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  exact
  if h : ∃ i : NormalizedChordPatch C, p ∈ i.domain then
    h.choose.value p
  else 0

theorem NormalizedChordPatch.glued_agrees {C : ℝ → ℝ → ℂ} (i : NormalizedChordPatch C) :
    EqOn (gluedChordFactor C) i.value i.domain := by
  intro p hp
  have hex : ∃ j : NormalizedChordPatch C, p ∈ j.domain := ⟨i,hp⟩
  classical
  rw [gluedChordFactor,dite_eq_left hex]
  exact hex.choose.overlap i ⟨hex.choose_spec,hp⟩

theorem gluedChordFactor_analytic (C : ℝ → ℝ → ℂ) :
    AnalyticOnNhd ℂ (gluedChordFactor C) (normalizedPatchUnion C) := by
  intro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have hO : IsOpen i.domain := isOpen_ball.prod isOpen_ball
  exact (i.analytic p hi).congr
    (Filter.Eventually.mono (hO.mem_nhds hi) fun _ h => (i.glued_agrees h).symm)

theorem gluedChordFactor_real_agreement {C : ℝ → ℝ → ℂ} {t x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) (htx : ((t:ℂ),(x:ℂ)) ∈ normalizedPatchUnion C) :
    gluedChordFactor C ((t:ℂ),(x:ℂ)) = C t x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp htx
  exact (i.glued_agrees hi).trans (i.agrees t x hx hi)

#print axioms gluedChordFactor_analytic
#print axioms gluedChordFactor_real_agreement
end Wigner.Oval

namespace Wigner.Oval
open Set Filter Topology Metric

def NormalizedChordPatch.shift {C : ℝ → ℝ → ℂ} (i : NormalizedChordPatch C)
    {T : ℝ} (hT : Function.Periodic C T) : NormalizedChordPatch C where
  angle := i.angle+T
  position := i.position
  position_mem := i.position_mem
  angleRadius := i.angleRadius
  positionRadius := i.positionRadius
  angle_pos := i.angle_pos
  position_pos := i.position_pos
  value := fun p => i.value (p.1-(T:ℂ),p.2)
  analytic := by
    intro p hp
    have he : (p.1-(T:ℂ),p.2) ∈ i.domain := by
      refine ⟨?_,hp.2⟩
      have h := hp.1
      rw [mem_ball,dist_eq_norm,Complex.ofReal_add] at h
      rw [mem_ball,dist_eq_norm]
      convert h using 2
      ring
    exact (i.analytic _ he).fun_comp (f := fun u : ℂ × ℂ => (u.1-(T:ℂ),u.2))
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).sub analyticAt_const |>.prod
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p))
  agrees := by
    intro t x hx hp
    have he : ((↑(t-T):ℂ),(x:ℂ)) ∈ i.domain := by
      refine ⟨?_,hp.2⟩
      have h := hp.1
      rw [mem_ball,dist_eq_norm,Complex.ofReal_add] at h
      rw [mem_ball,dist_eq_norm,Complex.ofReal_sub]
      convert h using 2
      ring
    rw [← Complex.ofReal_sub, i.agrees (t-T) x hx he]
    have h := congrFun (hT (t-T)) x
    rw [sub_add_cancel] at h
    exact h.symm

theorem gluedChordFactor_periodic_on {C : ℝ → ℝ → ℂ} {T : ℝ}
    (hT : Function.Periodic C T) {p : ℂ × ℂ} (hp : p ∈ normalizedPatchUnion C) :
    (p.1+(T:ℂ),p.2) ∈ normalizedPatchUnion C ∧
      gluedChordFactor C (p.1+(T:ℂ),p.2) = gluedChordFactor C p := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have he : (p.1+(T:ℂ),p.2) ∈ (i.shift hT).domain := by
    refine ⟨?_,hi.2⟩
    change (p.1+(T:ℂ)) ∈ ball (↑(i.angle+T):ℂ) i.angleRadius
    rw [mem_ball,dist_eq_norm,Complex.ofReal_add,add_sub_add_right_eq_sub]
    simpa only [dist_eq_norm] using mem_ball.mp hi.1
  exact ⟨mem_iUnion.mpr ⟨i.shift hT,he⟩, (i.shift hT).glued_agrees he |>.trans
    (by change i.value ((p.1+(T:ℂ))-(T:ℂ),p.2) = gluedChordFactor C p
        rw [add_sub_cancel_right]
        exact (i.glued_agrees hi).symm)⟩

theorem normalizedPatchUniformThickening {C : ℝ → ℝ → ℂ} {a b : ℝ}
    (hcover : ∀ t ∈ Icc a b, ∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion C) :
    ∃ δ > 0, cthickening δ ((fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) ''
      (Icc a b ×ˢ Icc (-1:ℝ) 1)) ⊆ normalizedPatchUnion C := by
  have hp : Continuous (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) := by fun_prop
  apply ((isCompact_Icc.prod isCompact_Icc).image hp).exists_cthickening_subset_open
  · exact isOpen_iUnion fun i => isOpen_ball.prod isOpen_ball
  · rintro _ ⟨⟨t,q⟩,htq,rfl⟩
    exact hcover t htq.1 q htq.2

#print axioms gluedChordFactor_periodic_on
#print axioms normalizedPatchUniformThickening
end Wigner.Oval
