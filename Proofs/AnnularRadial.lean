module
public import AnnularCount
public import ChordRadial

@[expose] public section

/-!
# The complex intersections and their ordinates for a periodic radius
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex 81-109 (blob 24243d13). The same pair works for all
powers, without choosing an analytic labeling of the two roots.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

lemma TwoRoots.eq_iff {r R : ℝ} {X : ℂ → ℂ} {x u v w : ℂ}
    (h : TwoRoots r R X x u v) (hw : w ∈ ringRegion r R) :
    X w = x ↔ w = u ∨ w = v := by
  obtain ⟨_,_,_,_,Q,_,hn,hf⟩ := h
  rw [← sub_eq_zero, (hf w hw).self_of_nhds]
  simp [hn w hw, sub_eq_zero]

set_option maxHeartbeats 1400000 in
theorem radial_complex_roots {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    let r := Real.exp (-η)
    let R := Real.exp η
    let U := {t : ℂ | |t.im| < σ}
    ∃ (V : Set ℂ) (K ε₀ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧ Convex ℝ V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < ε₀ →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      (∀ j, AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
        annulusMoment r R (polarX f p.1) (polarY f p.1) j p.2) (U ×ˢ V)) ∧
      ∀ t ∈ U, ∀ x ∈ V, ∃ u v : ℂ,
        TwoRoots r R (polarX f t) x u v ∧
        (∀ j, annulusMoment r R (polarX f t) (polarY f t) j x =
          polarY f t u ^ j + polarY f t v ^ j) ∧
        chordD r R (polarX f t) (polarY f t) x = (polarY f t u - polarY f t v)^2 / 4 ∧
        ‖chordD r R (polarX f t) (polarY f t) x - (1-x^2)‖ ≤ K * ε := by
  intro r R U
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr hη
  obtain ⟨V,δ,ho,hb,hi,hδ,count⟩ := annular_count hr hr' hR
  obtain ⟨W,K,e,hW,_,hw,hK,he,est⟩ := uniform_power_sums hr hr' hR
  obtain ⟨M,hM,hcoord⟩ := radial_coordinates hs
  let S := Complex.ofReal '' Icc (-1) 1
  have hc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have cv : Convex ℝ S := (convex_Icc (-1:ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  obtain ⟨d,hd,sub⟩ := hc.exists_thickening_subset_open (ho.inter hW) (subset_inter hi hw)
  refine ⟨thickening d S,K*M,min (min δ e / M) (1/(K*M)),isOpen_thickening,
    hb.subset (sub.trans inter_subset_left),cv.thickening d,self_subset_thickening hd S,
    by positivity,by positivity,?_⟩
  intro ε f hε hsmall hp hf herr
  have hU : IsOpen U := isOpen_lt Complex.continuous_im.abs continuous_const
  obtain ⟨hsmall₁,hsmall₂⟩ := lt_min_iff.mp hsmall
  have hme : M * ε < min δ e := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hsmall₁
  have hk : K * M * ε < 1 := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hsmall₂
  obtain ⟨hx,hy,hest⟩ := hcoord hε hp hf herr
  have hsub : ringRegion r R ⊆ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
    intro w hw'
    simpa [ringRegion, and_comm] using hw'
  have hbd : rims r R ⊆ ringRegion r R := fun _ h => boundary_ring (hr'.trans hR).le h
  have ax : AnalyticOnNhd ℂ (Function.uncurry (polarX f)) (U ×ˢ ringRegion r R) :=
    hx.mono (prod_mono_right hsub)
  have ay : AnalyticOnNhd ℂ (Function.uncurry (polarY f)) (U ×ˢ ringRegion r R) :=
    hy.mono (prod_mono_right hsub)
  have close (t : ℂ) (ht : t ∈ U) : diskError r R (M * ε) (polarX f t) (polarY f t) := by
    intro w h
    obtain ⟨a,b,c,_⟩ := hest t ht w (hsub (hbd h))
    exact ⟨a,b,c⟩
  have bound (t : ℂ) (ht : t ∈ U) := est (lt_min_iff.mp hme).2
    (X := polarX f t) (Y := polarY f t)
    ((ax.curry_right (x := t)).mono fun _ h => ⟨ht,hbd h⟩)
    ((ay.curry_right (x := t)).mono fun _ h => ⟨ht,hbd h⟩) (close t ht)
  refine ⟨annulusMoment_analyticOnNhd hr.le (zero_lt_one.trans hR).le hU isOpen_thickening
    (X := polarX f) (Y := polarY f) (ax.mono (prod_mono_right hbd))
    (ay.mono (prod_mono_right hbd)) (fun t ht x h => (bound t ht).1 x (subset_closure (sub h).2)), ?_⟩
  intro t ht x h
  obtain ⟨u,v,hu⟩ := count (X := polarX f t)
    ((ax.curry_right (x := t)).mono fun _ hw' => ⟨ht,hw'⟩)
    (fun w hw' => ((close t ht w hw').1).trans (lt_min_iff.mp hme).1.le) x (sub h).1
  have hm := hu.moment hr (Y := polarY f t)
    ((ay.curry_right (x := t)).mono fun _ hw' => ⟨ht,hw'⟩).differentiableOn
  refine ⟨u,v,hu,hm,discr_eq (by simpa only [pow_one] using hm 1) (hm 2),?_⟩
  obtain ⟨h₁,h₂⟩ := (bound t ht).2.2 x (subset_closure (sub h).2)
  rw [mul_assoc] at hk ⊢
  exact discr_close hk.le h₁ h₂

#print axioms radial_complex_roots
end Wigner.Strip.Chord
