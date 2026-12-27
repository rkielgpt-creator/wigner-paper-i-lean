module
public import WignerSupplementOneParameterActualChartAdjointDot
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology BigOperators

/-- Compact cover by the *combined* normalized whole-body and graded
bracket charts. Each selected parameter chart has its own finite
original word family. A single radius and every fixed-order derivative
bound work across the chosen finite charts, with no numeric rank
assumption or common global basis. -/
structure OneParamWordBodyChartCompactCoverDot {m : ℕ}
    (f : ℝ → ℝ → Fin m → ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
    (K : Set ℝ) where
  chart : ∀ p : K, OneParamWordBodyChartDot f p.1 B
  selected : Finset K
  radius : ℝ
  radius_pos : 0 < radius
  radius_half : ∀ p ∈ selected, radius ≤ (chart p).radius/2
  cover : ∀ u ∈ K, ∃ p ∈ selected, |u-p.1| < (chart p).radius/2 ∧
    ∀ x : ℝ, |x-u| ≤ radius → |x-p.1| ≤ (chart p).radius
  jets : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ selected,
    (∀ k : (chart p).table.indices,
      ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (chart p).radius,
        ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) =>
          (chart p).coeff k z.1 z.2.1 z.2.2) x‖ ≤ M) ∧
    (∀ δ ∈ Icc (0:ℝ) 1, ∀ i j k : (chart p).table.indices,
      ∀ x ∈ Metric.closedBall p.1 (chart p).table.radius,
        ‖iteratedFDeriv ℝ n (oneParamBracketScaledCoeffDot (chart p).table δ i j k) x‖ ≤ M)

/-- A compact parameter set provides a common margin inside the
actual combined charts, and uniform derivative constants on the
same selected compact domains for all orders. Empty compact sets
and parameter rank drops are included. -/
theorem oneParamWordBodyChart_compact_cover_dot {m : ℕ}
    (f : ℝ → ℝ → Fin m → ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
    (K : Set ℝ) (hK : IsCompact K)
    (hChart : ∀ p ∈ K, Nonempty (OneParamWordBodyChartDot f p B)) :
    Nonempty (OneParamWordBodyChartCompactCoverDot f B K) := by
  classical
  let C (p : K) : OneParamWordBodyChartDot f p.1 B := Classical.choice (hChart p.1 p.2)
  let U (p : K) := Metric.ball p.1 ((C p).radius/2)
  have hU : ∀ p : K, IsOpen (U p) := fun _ => Metric.isOpen_ball
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro u hu
    let p : K := ⟨u,hu⟩
    exact Set.mem_iUnion.mpr ⟨p,Metric.mem_ball_self (div_pos (C p).radius_pos zero_lt_two)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hcover
  have hR : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ S, |t| ≤ (C p).radius/2 := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    have hr : 0 < (C p).radius/2 := div_pos (C p).radius_pos zero_lt_two
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    have h : |t| < (C p).radius/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    exact h.le
  obtain ⟨r₀,hr₀,hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hR
  have hrLe (p : K) (hp : p ∈ S) : r₀ ≤ (C p).radius/2 := by
    have hb : r₀ ∈ Metric.closedBall (0:ℝ) r₀ := by
      simp [Metric.mem_closedBall,abs_of_pos hr₀]
    simpa only [abs_of_pos hr₀] using hrB hb p hp
  refine ⟨⟨C,S,r₀,hr₀,hrLe,?_,?_⟩⟩
  · intro u hu
    obtain ⟨p,hp,hpu⟩ := Set.mem_iUnion₂.mp (hS hu)
    have hdist : |u-p.1| < (C p).radius/2 := by
      simpa [U,Metric.mem_ball,Real.dist_eq] using hpu
    refine ⟨p,hp,hdist,?_⟩
    intro x hx
    calc
      |x-p.1| ≤ |x-u|+|u-p.1| := abs_sub_le _ _ _
      _ ≤ (C p).radius/2+(C p).radius/2 :=
        add_le_add (hx.trans (hrLe p hp)) hdist.le
      _ = (C p).radius := add_halves _
  · intro n
    let MB (p : K) := ((C p).jets n).choose
    let MT (p : K) := (oneParamBracket_scaled_jets_dot (C p).table n).choose
    have hMB (p : K) : 0 ≤ MB p ∧ ∀ k : (C p).table.indices,
        ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) (C p).radius,
          ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) =>
            (C p).coeff k z.1 z.2.1 z.2.2) x‖ ≤ MB p := ((C p).jets n).choose_spec
    have hMT (p : K) : 0 ≤ MT p ∧ ∀ δ ∈ Icc (0:ℝ) 1, ∀ i j k : (C p).table.indices,
        ∀ x ∈ Metric.closedBall p.1 (C p).table.radius,
          ‖iteratedFDeriv ℝ n (oneParamBracketScaledCoeffDot (C p).table δ i j k) x‖ ≤ MT p :=
      (oneParamBracket_scaled_jets_dot (C p).table n).choose_spec
    have hNonneg (p : K) : 0 ≤ MB p+MT p := add_nonneg (hMB p).1 (hMT p).1
    refine ⟨∑ p ∈ S, (MB p+MT p),Finset.sum_nonneg (fun p _ => hNonneg p),?_⟩
    intro p hp
    have hDom : MB p+MT p ≤ ∑ q ∈ S, (MB q+MT q) :=
      Finset.single_le_sum (fun q _ => hNonneg q) hp
    constructor
    · intro k x hx
      exact ((hMB p).2 k x hx).trans ((le_add_of_nonneg_right (hMT p).1).trans hDom)
    · intro δ hδ i j k x hx
      exact ((hMT p).2 δ hδ i j k x hx).trans ((le_add_of_nonneg_left (hMB p).1).trans hDom)

/-- At each compact-family parameter, the *same* selected chart
provides the true full normalized body and the true scaled bracket
identities on a common time and parameter margin. -/
theorem oneParamWordBodyChartCompact_actual_identities_dot {m : ℕ}
    {f : ℝ → ℝ → Fin m → ℝ}
    {B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)}
    {K : Set ℝ} (A : OneParamWordBodyChartCompactCoverDot f B K)
    (u : ℝ) (hu : u ∈ K) :
    ∃ p ∈ A.selected, ∀ x : ℝ, |x-u| ≤ A.radius →
      (∀ δ ∈ Icc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ A.radius → ∀ l : Fin m,
        δ*f (δ*t) x l = ∑ k : (A.chart p).table.indices,
          (A.chart p).coeff k δ t (x-p.1)*
            (δ^(oneParamBracketWordDegreeDot k.1)*oneParamLineBracketWordDot f B k.1 x l)) ∧
      (∀ (δ : ℝ) (i j : (A.chart p).table.indices),
        B (δ^(oneParamBracketWordDegreeDot i.1) • oneParamLineBracketWordDot f B i.1 x)
          (δ^(oneParamBracketWordDegreeDot j.1) • oneParamLineBracketWordDot f B j.1 x) =
        ∑ k : (A.chart p).table.indices, oneParamBracketScaledCoeffDot (A.chart p).table δ i j k x •
          (δ^(oneParamBracketWordDegreeDot k.1) • oneParamLineBracketWordDot f B k.1 x)) := by
  obtain ⟨p,hp,_,hNear⟩ := A.cover u hu
  refine ⟨p,hp,?_⟩
  intro x hx
  have hParam := hNear x hx
  have hHalf : (A.chart p).radius/2 ≤ (A.chart p).radius :=
    div_le_self (A.chart p).radius_pos.le one_le_two
  have hrad : A.radius ≤ (A.chart p).radius := (A.radius_half p hp).trans hHalf
  constructor
  · intro δ hδ t ht l
    have h := (A.chart p).identity δ hδ t (x-p.1) (ht.trans hrad) hParam l
    simpa only [sub_add_cancel] using h
  · intro δ i j
    have hb : x ∈ Metric.closedBall p.1 (A.chart p).table.radius := by
      rw [Metric.mem_closedBall,Real.dist_eq]
      exact hParam.trans (A.chart p).radius_table
    exact oneParamWordBodyChart_scaled_bracket_dot (A.chart p) δ i j hb

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → ℝ → G)

/-- Actual compact one-real-parameter analytic group families:
common finite selected word/body charts for the true left body and
the true adjoint differential of their own chart. The fixed finite
coordinate equivalence is selected intrinsically from finite
dimensionality, not from a parameter-dependent rank. -/
theorem oneParamLine_intrinsic_compact_word_body_cover_dot (K : Set ℝ) (hK : IsCompact K)
    (hg : PaperAnalyticGroupFamilyDot C K g) :
    Nonempty (OneParamWordBodyChartCompactCoverDot
      (oneParamLineBodyCoordinateDot C g (oneParamActualChartCoordinateEquivDot E).toContinuousLinearMap)
      (oneParamActualChartCoordinateBracketDot C (oneParamActualChartCoordinateEquivDot E)) K) :=
  oneParamWordBodyChart_compact_cover_dot _ _ K hK
    (fun p hp => oneParamLine_intrinsic_adjoint_word_bodyChart_finrank_dot C g K hg p hp)

end Actual

#check OneParamWordBodyChartCompactCoverDot
#print axioms OneParamWordBodyChartCompactCoverDot
#check oneParamWordBodyChart_compact_cover_dot
#print axioms oneParamWordBodyChart_compact_cover_dot
#check oneParamWordBodyChartCompact_actual_identities_dot
#print axioms oneParamWordBodyChartCompact_actual_identities_dot
#check oneParamLine_intrinsic_compact_word_body_cover_dot
#print axioms oneParamLine_intrinsic_compact_word_body_cover_dot

end Wigner.Supplement51.Parametric
