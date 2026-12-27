module
public import EndpointExclusionDef
public import EndpointReflection
public import Mathlib.Analysis.Convex.Slope

@[expose] public section

/-! Reduction of a proper open interval to a finite left endpoint.
The restricted epigraph only sees heights on the interval, so we may
replace the height by its zero extension. A supporting affine function
at one interior point supplies the global lower bound. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Set Filter MeasureTheory Topology

variable {D : Set ℝ} {f : ℝ → ℝ}

private theorem endpoint_neighbors (ho : IsOpen D) {x : ℝ} (hx : x ∈ D) :
    ∃ u v : ℝ, u ∈ D ∧ v ∈ D ∧ u < x ∧ x < v := by
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨x-r/2,x+r/2,hi ?_,hi ?_,by linarith,by linarith⟩
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

/-- A supporting line on an open interval from the infimum of right
secant slopes. No differentiability is needed at the support point. -/
theorem endpoint_support_line (ho : IsOpen D) (hn : D.Nonempty) (hc : ConvexOn ℝ D f) :
    ∃ m b : ℝ, ∀ y ∈ D, m*y+b ≤ f y := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,v,huD,hvD,hux,hxv⟩ := endpoint_neighbors ho hx
  let S := slope f x '' (D ∩ Ioi x)
  have hS : S.Nonempty := ⟨slope f x v,v,⟨hvD,hxv⟩,rfl⟩
  have hB : BddBelow S := by
    refine ⟨slope f u x,?_⟩
    rintro _ ⟨y,⟨hy,hxy⟩,rfl⟩
    simpa only [slope_def_field] using hc.slope_mono_adjacent huD hy hux hxy
  let m := sInf S
  refine ⟨m,f x-m*x,?_⟩
  intro y hy
  rcases lt_trichotomy y x with h | rfl | h
  · have he : slope f y x ≤ m := by
      apply le_csInf hS
      rintro _ ⟨z,⟨hz,hxz⟩,rfl⟩
      simpa only [slope_def_field] using hc.slope_mono_adjacent hy hz h hxz
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at he
    linarith
  · linarith
  · have he : m ≤ slope f x y := csInf_le hB ⟨y,⟨hy,h⟩,rfl⟩
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at he
    linarith

theorem endpoint_support_bound (ho : IsOpen D) (hn : D.Nonempty) (hc : ConvexOn ℝ D f)
    (a : ℝ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ y ∈ D, -B-A*|y-a| ≤ f y := by
  obtain ⟨m,b,hm⟩ := endpoint_support_line ho hn hc
  refine ⟨|m|,|m*a+b|,abs_nonneg _,abs_nonneg _,?_⟩
  intro y hy
  have he := neg_abs_le (m*(y-a))
  rw [abs_mul] at he
  linarith only [he,neg_abs_le (m*a+b),hm y hy]

/-- The first segment in an open interval with finite infimum. -/
theorem endpoint_initial_segment (ho : IsOpen D) (hn : D.Nonempty)
    (hc : Convex ℝ D) (hb : BddBelow D) :
    ∃ a L : ℝ, 0 < L ∧ (∀ y, y < a → y ∉ D) ∧ Ioc a (a+2*L) ⊆ D := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨u,_,huD,_,hux,_⟩ := endpoint_neighbors ho hx
  have hx' := (csInf_le hb huD).trans_lt hux
  refine ⟨sInf D,(x-sInf D)/2,by linarith,fun y hy hyD => hy.not_ge (csInf_le hb hyD),?_⟩
  rintro y ⟨hy,hy'⟩
  obtain ⟨v,hv,hvy⟩ := exists_lt_of_csInf_lt ⟨x,hx⟩ hy
  exact hc.isPreconnected.Icc_subset hv hx ⟨hvy.le,by linarith⟩

/-- A point outside a proper interval bounds the interval on one side. -/
theorem endpoint_bounded_side (hc : Convex ℝ D) (hp : D ≠ univ) :
    BddBelow D ∨ BddAbove D := by
  have hmiss : ∃ a : ℝ, a ∉ D := by
    by_contra! h
    exact hp (Set.eq_univ_of_forall h)
  obtain ⟨a,ha⟩ := hmiss
  by_cases h : ∀ x ∈ D, a ≤ x
  · exact Or.inl ⟨a,by intro x hx; exact h x hx⟩
  push Not at h
  obtain ⟨u,hu,hua⟩ := h
  refine Or.inr ⟨a,?_⟩
  intro v hv
  by_contra! hav
  exact ha (hc.isPreconnected.Icc_subset hu hv ⟨hua.le,hav.le⟩)

theorem endpoint_exclusion_bddBelow (hleft : FiniteLeftEndpointExclusion)
    (ho : IsOpen D) (hn : D.Nonempty) (hb : BddBelow D) (hc : ConvexOn ℝ D f)
    (hf : ContinuousOn f D) (k : ℕ) :
    ¬ IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k := by
  obtain ⟨a,L,hL,ha,hi⟩ := endpoint_initial_segment ho hn hc.1 hb
  obtain ⟨A,B,hA,hB,hlo⟩ := endpoint_support_bound ho hn hc a
  classical
  let g := D.indicator f
  have he : EqOn g f D := fun _ h => Set.indicator_of_mem h f
  have hm : Measurable g := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) ho.measurableSet
  have hs : {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im} = {z : ℂ | z.re ∈ D ∧ g z.re ≤ z.im} := by
    ext z
    change (z.re ∈ D ∧ f z.re ≤ z.im) ↔ (z.re ∈ D ∧ g z.re ≤ z.im)
    exact and_congr_right fun h => by rw [he h]
  rw [hs]
  exact hleft D g a L A B ho (hf.congr he) hm hL hA hB ha hi
    (fun y hy => by rw [he hy]; exact hlo y hy) k

theorem proper_interval_exclusion_of_left (hleft : FiniteLeftEndpointExclusion) :
    ProperIntervalExclusion := by
  intro D f ho hn hc hp hcf hf k hk
  rcases endpoint_bounded_side hc hp with hb | ⟨b,hb⟩
  · exact endpoint_exclusion_bddBelow hleft ho hn hb hcf hf k hk
  let S := (fun x : ℝ => -x) ⁻¹' D
  let g := fun x : ℝ => f (-x)
  have hS : IsOpen S := ho.preimage continuous_neg
  have hnS : S.Nonempty := by
    obtain ⟨u,hu⟩ := hn
    refine ⟨-u,?_⟩
    change - -u ∈ D
    rwa [neg_neg]
  have hbS : BddBelow S := by
    refine ⟨-b,?_⟩
    intro y hy
    simpa only [neg_neg] using neg_le_neg (hb (show -y ∈ D from hy))
  have hcS : ConvexOn ℝ S g := by
    have he (x y r s : ℝ) : -(r • x+s • y) = r • (-x)+s • (-y) := by
      simp only [smul_eq_mul]
      ring
    constructor
    · intro x hx y hy r s hr hs h
      change -(r • x+s • y) ∈ D
      rw [he]
      exact hc (show -x ∈ D from hx) (show -y ∈ D from hy) hr hs h
    · intro x hx y hy r s hr hs h
      unfold g
      rw [he]
      exact hcf.2 (show -x ∈ D from hx) (show -y ∈ D from hy) hr hs h
  have hfS : ContinuousOn g S := hf.comp continuous_neg.continuousOn (fun _ hy => hy)
  exact endpoint_exclusion_bddBelow hleft hS hnS hbS hcS hfS k (endpoint_position_index hk)

#print axioms endpoint_support_bound
#print axioms endpoint_initial_segment
#print axioms proper_interval_exclusion_of_left
end Wigner.NegativeCorrection
