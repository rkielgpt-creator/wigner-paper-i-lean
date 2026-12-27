module

public import WignerPaperISteinStreetAnalyticDirectionalWitnessDot
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace Wigner.SupplementPV.AnalyticWordControlDot

/-- A compact continuous family of pointwise nonzero witnesses admits a
finite family and a strictly positive uniform lower bound. No finite
dimension, rank splitting, or cardinal bound is assumed here. -/
theorem compact_continuous_nonzero_finite_dot {X I : Type*}
    [TopologicalSpace X] [CompactSpace X] (g : I → X → ℝ)
    (hg : ∀ i, Continuous (g i)) (hnz : ∀ x, ∃ i, g i x ≠ 0) :
    ∃ S : Finset I, ∃ δ : ℝ, 0 < δ ∧
      ∀ x, ∃ i ∈ S, δ < |g i x| := by
  classical
  let idx : X → I := fun x => Classical.choose (hnz x)
  have hi : ∀ x, g (idx x) x ≠ 0 := fun x => Classical.choose_spec (hnz x)
  let a : X → ℝ := fun x => |g (idx x) x| / 2
  have ha : ∀ x, 0 < a x := by
    intro x
    change 0 < |g (idx x) x| / 2
    exact div_pos (abs_pos.mpr (hi x)) (by norm_num)
  have hlt : ∀ x, a x < |g (idx x) x| := by
    intro x
    change |g (idx x) x| / 2 < |g (idx x) x|
    linarith only [abs_pos.mpr (hi x)]
  let V : X → Set X := fun x => {y | a x < |g (idx x) y|}
  have hVo : ∀ x, IsOpen (V x) := by
    intro x
    exact isOpen_lt continuous_const (hg (idx x)).abs
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, V x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,hlt x⟩
  obtain ⟨T,hT⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover V hVo hcover
  by_cases hne : T.Nonempty
  · obtain ⟨x0,_,hmin⟩ := T.exists_max_image (fun x => -a x) hne
    refine ⟨T.image idx,a x0,ha x0,?_⟩
    intro x
    obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    have hle : a x0 ≤ a p := by linarith only [hmin p hp]
    exact ⟨idx p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      lt_of_le_of_lt hle (show a p < |g (idx p) x| from hxp)⟩
  · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅,1,zero_lt_one,?_⟩
    intro x
    have hx := hT (Set.mem_univ x)
    simp [hT0] at hx

/-- The stronger metric version uses actual continuity at each compact-set
point. A single selected witness works on a whole ambient ball of uniform
radius, not merely at a point or on the intersection with the compact set.
The proof shrinks each original ball by two before the finite subcover. -/
theorem compact_continuous_nonzero_finite_ball_dot {X I : Type*}
    [PseudoMetricSpace X] (K : Set X) (hK : IsCompact K) (g : I → X → ℝ)
    (hg : ∀ i x, x ∈ K → ContinuousAt (g i) x)
    (hnz : ∀ x ∈ K, ∃ i, g i x ≠ 0) :
    ∃ S : Finset I, ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∀ x ∈ K, ∃ i ∈ S, ∀ y, dist y x < ρ → δ < |g i y| := by
  classical
  let idx : K → I := fun p => Classical.choose (hnz (p : X) p.property)
  have hi : ∀ p : K, g (idx p) (p : X) ≠ 0 :=
    fun p => Classical.choose_spec (hnz (p : X) p.property)
  let a : K → ℝ := fun p => |g (idx p) (p : X)| / 2
  have ha : ∀ p : K, 0 < a p := by
    intro p
    change 0 < |g (idx p) (p : X)| / 2
    exact div_pos (abs_pos.mpr (hi p)) (by norm_num)
  have hlt : ∀ p : K, a p < |g (idx p) (p : X)| := by
    intro p
    change |g (idx p) (p : X)| / 2 < |g (idx p) (p : X)|
    linarith only [abs_pos.mpr (hi p)]
  have hl : ∀ p : K, ∃ r : ℝ, 0 < r ∧
      Metric.ball (p : X) r ⊆ {y | a p < |g (idx p) y|} := by
    intro p
    have hc : ContinuousAt (fun y : X => |g (idx p) y|) (p : X) :=
      (hg (idx p) (p : X) p.property).abs
    have he : {y : X | a p < |g (idx p) y|} ∈ 𝓝 (p : X) :=
      hc.preimage_mem_nhds (Ioi_mem_nhds (hlt p))
    exact Metric.mem_nhds_iff.mp he
  choose r hr hb using hl
  let V : K → Set X := fun p => Metric.ball (p : X) (r p / 2)
  have hVo : ∀ p, IsOpen (V p) := fun _ => Metric.isOpen_ball
  have hcover : K ⊆ ⋃ p, V p := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact Metric.mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num))
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V hVo hcover
  by_cases hne : T.Nonempty
  · obtain ⟨p0,_,hamin⟩ := T.exists_max_image (fun p => -a p) hne
    obtain ⟨p1,_,hrmin⟩ := T.exists_max_image (fun p => -(r p / 2)) hne
    refine ⟨T.image idx,a p0,r p1 / 2,ha p0,div_pos (hr p1) (by norm_num),?_⟩
    intro x hx
    obtain ⟨p,hp,hxp⟩ := Set.mem_iUnion₂.mp (hT hx)
    refine ⟨idx p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    intro y hy
    have hxp' : dist x (p : X) < r p / 2 := hxp
    have hrr : r p1 / 2 ≤ r p / 2 := by linarith only [hrmin p hp]
    have hyP : dist y (p : X) < r p := by
      have htri := dist_triangle y x (p : X)
      linarith only [htri,hxp',hy,hrr]
    have hay : a p < |g (idx p) y| := hb p hyP
    have haa : a p0 ≤ a p := by linarith only [hamin p hp]
    exact lt_of_le_of_lt haa hay
  · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅,1,1,zero_lt_one,zero_lt_one,?_⟩
    intro x hx
    have hx' := hT hx
    simp [hT0] at hx'

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact parameter-space product of actual analytic functions with
nonzero member at every parameter has finite, uniformly nonzero *actual
line derivatives* on ambient balls. The positive threshold is derived,
not assumed as a determinant hypothesis. Parameters may vary over any
compact subset of the product. Joint continuity of the actual jets at
that subset is explicit. -/
theorem compact_analytic_finite_unit_direction_ball_dot
    (f : P → E → ℝ) (A : Set P) (U : Set E)
    (K : Set (P × E)) (hK : IsCompact K) (hKU : K ⊆ A ×ˢ U)
    (hU : IsPreconnected U)
    (hf : ∀ p ∈ A, AnalyticOnNhd ℝ (f p) U)
    (hnonzero : ∀ p ∈ A, ∃ x ∈ U, f p x ≠ 0)
    (hcont : ∀ (n : ℕ) (v : E) z, z ∈ K →
      ContinuousAt (fun z : P × E => analyticLineDerivativeDot n (f z.1) z.2 v) z) :
    ∃ S : Finset (ℕ × E), ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      (∀ i ∈ S, i.1 = 0 ∨ ‖i.2‖ = 1) ∧
      ∀ z ∈ K, ∃ i ∈ S, ∀ y : P × E, dist y z < ρ →
        δ < |analyticLineDerivativeDot i.1 (f y.1) y.2 i.2| := by
  classical
  let I := {i : ℕ × E // i.1 = 0 ∨ ‖i.2‖ = 1}
  let g : I → (P × E) → ℝ := fun i z =>
    analyticLineDerivativeDot i.val.1 (f z.1) z.2 i.val.2
  have hg : ∀ i z, z ∈ K → ContinuousAt (g i) z := by
    intro i z hz
    exact hcont i.val.1 i.val.2 z hz
  have hnz : ∀ z ∈ K, ∃ i : I, g i z ≠ 0 := by
    intro z hz
    have hz' : z.1 ∈ A ∧ z.2 ∈ U := hKU hz
    obtain ⟨n,v,hunit,hnv⟩ :=
      analytic_nonzero_some_unit_line_derivative_dot
        (hf z.1 hz'.1) hU hz'.2 (hnonzero z.1 hz'.1)
    exact ⟨⟨(n,v),hunit⟩,hnv⟩
  obtain ⟨S,δ,ρ,hδ,hρ,hS⟩ := compact_continuous_nonzero_finite_ball_dot K hK g hg hnz
  refine ⟨S.image Subtype.val,δ,ρ,hδ,hρ,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro z hz
    obtain ⟨i,hi,hball⟩ := hS z hz
    exact ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hball⟩

/-- Scalar finite type with one common derivative-order bound and one
common full-ball radius. Unit directions are retained for positive order. -/
theorem compact_analytic_uniform_finite_type_ball_dot
    (f : P → E → ℝ) (A : Set P) (U : Set E)
    (K : Set (P × E)) (hK : IsCompact K) (hKU : K ⊆ A ×ˢ U)
    (hU : IsPreconnected U)
    (hf : ∀ p ∈ A, AnalyticOnNhd ℝ (f p) U)
    (hnonzero : ∀ p ∈ A, ∃ x ∈ U, f p x ≠ 0)
    (hcont : ∀ (n : ℕ) (v : E) z, z ∈ K →
      ContinuousAt (fun z : P × E => analyticLineDerivativeDot n (f z.1) z.2 v) z) :
    ∃ N : ℕ, ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∀ z ∈ K, ∃ n : ℕ, ∃ v : E, n ≤ N ∧ (n = 0 ∨ ‖v‖ = 1) ∧
        ∀ y : P × E, dist y z < ρ →
          δ < |analyticLineDerivativeDot n (f y.1) y.2 v| := by
  classical
  obtain ⟨S,δ,ρ,hδ,hρ,hunit,hS⟩ :=
    compact_analytic_finite_unit_direction_ball_dot f A U K hK hKU hU hf hnonzero hcont
  refine ⟨S.sup Prod.fst,δ,ρ,hδ,hρ,?_⟩
  intro z hz
  obtain ⟨i,hi,hball⟩ := hS z hz
  exact ⟨i.1,i.2,Finset.le_sup (f := Prod.fst) hi,hunit i hi,hball⟩

#print axioms compact_continuous_nonzero_finite_dot
#print axioms compact_continuous_nonzero_finite_ball_dot
#print axioms compact_analytic_finite_unit_direction_ball_dot
#print axioms compact_analytic_uniform_finite_type_ball_dot

end Wigner.SupplementPV.AnalyticWordControlDot
