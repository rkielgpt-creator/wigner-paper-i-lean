module
public import CompactSlices

@[expose] public section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Wigner.Strip.Interior
local instance (a b : ℝ) : CompactSpace (↥[[a,b]]) := isCompact_iff_compactSpace.mp isCompact_uIcc
private lemma interval_functional (a b : ℝ) :
    ∃ L : C([[a,b]], ℂ) →L[ℂ] ℂ,
      ∀ (f : C([[a,b]], ℂ)) (g : ℝ → ℂ),
        (∀ w : [[a,b]], f w = g w) → L f = ∫ x in a..b, g x := by
  classical
  let S := [[a,b]]
  let extF (f : C(S, ℂ)) (z : ℝ) : ℂ := if hz : z ∈ S then f ⟨z, hz⟩ else 0
  have he (f : C(S, ℂ)) (z : ℝ) (hz : z ∈ S) : extF f z = f ⟨z, hz⟩ := dite_eq_left hz
  have hi (f : C(S, ℂ)) : IntervalIntegrable (extF f) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr fun z => (he f z z.property).symm
  let l : C(S, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x in a..b, extF f x
      map_add' := by
        intro f g
        rw [← intervalIntegral.integral_add (hi f) (hi g)]
        apply intervalIntegral.integral_congr
        intro z hz
        simp [extF, show z ∈ S from hz]
      map_smul' := by
        intro a f
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        apply intervalIntegral.integral_congr
        intro z hz
        simp [extF, show z ∈ S from hz] }
  have hb (f : C(S, ℂ)) : ‖l f‖ ≤ |b-a| * ‖f‖ := by
    rw [mul_comm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := extF f) ?_
    intro z hz
    rw [he f z (uIoc_subset_uIcc hz)]
    exact f.norm_coe_le_norm _
  refine ⟨l.mkContinuous _ hb, ?_⟩
  intro f g hg
  apply intervalIntegral.integral_congr (f := extF f)
  intro z hz
  exact (he f z hz).trans (hg ⟨z, hz⟩)



variable {U V : Set ℂ} {a b : ℝ}

private lemma slice_integral (hU : IsOpen U) {F : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ [[a,b]]))
    (hd : ∀ u ∈ [[a,b]], DifferentiableOn ℂ (fun t => F t u) U) :
    DifferentiableOn ℂ (fun t => ∫ u in a..b, F t u) U := by
  obtain ⟨g,hg,he⟩ := analytic_slices hU (fun t (w : [[a,b]]) => F t w)
    (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,p.2.property⟩)) (fun w => hd _ w.property)
  obtain ⟨L,hL⟩ := interval_functional a b
  exact (L.differentiable.comp_differentiableOn hg.differentiableOn).congr
    (fun t ht => (hL _ _ (he t ht)).symm)

lemma cont_interval {E : Type*} [TopologicalSpace E] {D : Set E} {F : E → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (D ×ˢ [[a,b]])) :
    ContinuousOn (fun p => ∫ u in a..b, F p u) D := by
    classical
    have hcont (p : E) (hp : p ∈ D) : ContinuousOn (F p) [[a,b]] :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hp,hu⟩)
    let G (p : E) : C([[a,b]],ℂ) := if hp : p ∈ D then
      ⟨_, continuousOn_iff_continuous_domRestrict.mp (hcont p hp)⟩ else 0
    have he (p : E) (hp : p ∈ D) (w : [[a,b]]) : G p w = F p w := by
      rw [show G p = _ from dite_eq_left hp]
      rfl
    have hg : ContinuousOn G (D) := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      exact (hc.comp (s := (D) ×ˢ (univ : Set ↥[[a,b]])) (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1,p.2.property⟩)).congr fun p hp => he _ hp.1 _
    obtain ⟨L,hL⟩ := interval_functional a b
    exact (L.continuous.comp_continuousOn hg).congr (fun p hp => (hL _ _ (he p hp)).symm)

/-- Joint holomorphy under integration over any fixed compact real interval. -/
theorem joint_interval (hU : IsOpen U) (hV : IsOpen V) {F : (ℂ × ℂ) → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) ((U ×ˢ V) ×ˢ [[a,b]]))
    (ha : ∀ u ∈ [[a,b]], AnalyticOnNhd ℂ (fun p => F p u) (U ×ˢ V)) :
    AnalyticOnNhd ℂ (fun p => ∫ u in a..b, F p u) (U ×ˢ V) := by
  apply joint hU hV
  · exact cont_interval hc
  · intro x hx
    apply slice_integral hU (F := fun t => F (t,x))
    · exact hc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨hp.1,hx⟩,hp.2⟩
    · intro u hu
      exact ((ha u hu).curry_left (y := x)).differentiableOn.mono fun _ ht => ⟨ht,hx⟩
  · intro t ht
    apply slice_integral hV (F := fun x => F (t,x))
    · exact hc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨⟨ht,hp.1⟩,hp.2⟩
    · intro u hu
      exact ((ha u hu).curry_right (x := t)).differentiableOn.mono fun _ hx => ⟨ht,hx⟩

#print axioms joint_interval
end Wigner.Strip.Interior
