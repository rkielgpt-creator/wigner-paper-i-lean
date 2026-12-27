module
public import WignerPaperISteinStreetAnalyticDirectionalWitnessDot
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Compact uniform finite type along the actual fibers of
a merely topological parameter space. This variant uses
finite open product rectangles and a uniform radius in the
normed word parameter alone. It applies immediately to the
compact closure of countably many coefficient arrays with
product topology, without imposing a false infinite Pi norm
or a stronger artificial metric. The older full-product-
metric theorem can remain unchanged. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Filter Metric
open scoped Topology

/-- Actual continuous nonzero witnesses on a compact subset
of P×E, with P only topological. A single finite witness and
one common positive radius work on each fixed P fiber.
Finite open product rectangles are shrunk only in E. -/
theorem compact_continuous_nonzero_finite_fiber_ball_dot {P E I : Type*}
    [TopologicalSpace P] [PseudoMetricSpace E]
    (K : Set (P×E)) (hK : IsCompact K) (g : I→(P×E)→ℝ)
    (hg : ∀ i z,z∈K → ContinuousAt (g i) z)
    (hnz : ∀ z∈K,∃ i,g i z≠0) :
    ∃ S : Finset I, ∃ δ ρ : ℝ, 0<δ ∧ 0<ρ ∧
      ∀ z∈K,∃ i∈S,∀ y : E,dist y z.2<ρ → δ < |g i (z.1,y)| := by
  classical
  let idx : K→I := fun p=>Classical.choose (hnz (p : P×E) p.property)
  have hi : ∀ p : K,g (idx p) (p : P×E)≠0 :=
    fun p=>Classical.choose_spec (hnz (p : P×E) p.property)
  let a : K→ℝ := fun p=>|g (idx p) (p : P×E)|/2
  have ha (p : K) : 0<a p := div_pos (abs_pos.mpr (hi p)) (by norm_num)
  have hlt (p : K) : a p < |g (idx p) (p : P×E)| := by
    dsimp only [a]
    linarith [abs_pos.mpr (hi p)]
  have hRect : ∀ p : K,∃ O : Set P,∃ r : ℝ,IsOpen O ∧ (p:P×E).1∈O ∧ 0<r ∧
      O×ˢ Metric.ball (p:P×E).2 r ⊆ {z : P×E | a p < |g (idx p) z|} := by
    intro p
    have hc : ContinuousAt (fun z : P×E=>|g (idx p) z|) (p:P×E) :=
      (hg (idx p) (p:P×E) p.property).abs
    have he : {z : P×E | a p < |g (idx p) z|}∈𝓝 (p:P×E) :=
      hc.preimage_mem_nhds (Ioi_mem_nhds (hlt p))
    obtain ⟨O,V,hO,hpO,hV,hpV,hOV⟩ := mem_nhds_prod_iff'.mp he
    obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
    exact ⟨O,r,hO,hpO,hr,fun z hz=>hOV ⟨hz.1,hrV hz.2⟩⟩
  choose O r hO hpO hr hRect' using hRect
  let V : K→Set (P×E) := fun p=>O p×ˢ Metric.ball (p:P×E).2 (r p/2)
  have hVo (p : K) : IsOpen (V p) := (hO p).prod Metric.isOpen_ball
  have hcover : K⊆⋃ p,V p := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,⟨hpO ⟨z,hz⟩,Metric.mem_ball_self (div_pos (hr ⟨z,hz⟩) (by norm_num))⟩⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover V hVo hcover
  by_cases hn : T.Nonempty
  · obtain ⟨p₀,_,haMin⟩ := T.exists_max_image (fun p=> -a p) hn
    obtain ⟨p₁,_,hrMin⟩ := T.exists_max_image (fun p=> -(r p/2)) hn
    refine ⟨T.image idx,a p₀,r p₁/2,ha p₀,div_pos (hr p₁) (by norm_num),?_⟩
    intro z hz
    obtain ⟨p,hp,hzp⟩ := Set.mem_iUnion₂.mp (hT hz)
    refine ⟨idx p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    intro y hy
    have hzp₁ : z.1∈O p := hzp.1
    have hzp₂ : dist z.2 (p:P×E).2<r p/2 := hzp.2
    have hrr : r p₁/2≤r p/2 := by linarith only [hrMin p hp]
    have hyP : dist y (p:P×E).2<r p := by
      have htri := dist_triangle y z.2 (p:P×E).2
      linarith only [htri,hzp₂,hy,hrr]
    have hay : a p < |g (idx p) (z.1,y)| := hRect' p ⟨hzp₁,hyP⟩
    have haa : a p₀≤a p := by linarith only [haMin p hp]
    exact lt_of_le_of_lt haa hay
  · have hT0 : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    refine ⟨∅,1,1,zero_lt_one,zero_lt_one,?_⟩
    intro z hz
    have hh := hT hz
    simp [hT0] at hh

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual analytic nonzero family on connected U, with
topological parameters, actual line jets continuous at the
compact fiber set. A finite list of unit derivative
directions and a uniform radius in each fixed parameter
fiber are obtained (the exact sublevel hypothesis). -/
theorem compact_analytic_uniform_finite_type_fiber_ball_dot
    (f : P→E→ℝ) (A : Set P) (U : Set E)
    (K : Set (P×E)) (hK : IsCompact K) (hKU : K⊆A×ˢ U)
    (hU : IsPreconnected U) (hf : ∀ p∈A,AnalyticOnNhd ℝ (f p) U)
    (hnonzero : ∀ p∈A,∃ x∈U,f p x≠0)
    (hcont : ∀ (n : ℕ) (v : E) z,z∈K →
      ContinuousAt (fun z : P×E=>analyticLineDerivativeDot n (f z.1) z.2 v) z) :
    ∃ N : ℕ,∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧
      ∀ z∈K,∃ n : ℕ,∃ v : E,n≤N ∧ (n=0 ∨ ‖v‖=1) ∧
        ∀ y : E,dist y z.2<ρ → δ < |analyticLineDerivativeDot n (f z.1) y v| := by
  classical
  let I := {i : ℕ×E // i.1=0 ∨ ‖i.2‖=1}
  let g : I→(P×E)→ℝ := fun i z=>analyticLineDerivativeDot i.val.1 (f z.1) z.2 i.val.2
  have hg : ∀ i z,z∈K → ContinuousAt (g i) z :=
    fun i z hz=>hcont i.val.1 i.val.2 z hz
  have hnz : ∀ z∈K,∃ i : I,g i z≠0 := by
    intro z hz
    have hz' : z.1∈A ∧ z.2∈U := hKU hz
    obtain ⟨n,v,hunit,hnv⟩ := analytic_nonzero_some_unit_line_derivative_dot
      (hf z.1 hz'.1) hU hz'.2 (hnonzero z.1 hz'.1)
    exact ⟨⟨(n,v),hunit⟩,hnv⟩
  obtain ⟨S,δ,ρ,hδ,hρ,hS⟩ := compact_continuous_nonzero_finite_fiber_ball_dot K hK g hg hnz
  refine ⟨S.sup (fun i=>i.val.1),δ,ρ,hδ,hρ,?_⟩
  intro z hz
  obtain ⟨i,hi,hball⟩ := hS z hz
  exact ⟨i.val.1,i.val.2,Finset.le_sup (f:=fun j : I=>j.val.1) hi,i.property,hball⟩

#print axioms compact_continuous_nonzero_finite_fiber_ball_dot
#print axioms compact_analytic_uniform_finite_type_fiber_ball_dot
end Wigner.SupplementPV.AnalyticWordControlDot
