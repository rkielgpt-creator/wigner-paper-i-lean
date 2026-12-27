module
public import WignerSupplementOneParameterWeightedFiniteOriginalDot
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- A local actual finite weighted coefficient chart for a scalar real
parameter, with a fixed closed neighborhood on which every coefficient
is genuinely analytic. The parameter base point is not assumed regular
for the ranks of the original coefficient functions. -/
structure OneParamWeightedChartDot {d : ℕ} (f : ℝ → ℝ → Fin d → ℝ) (p : ℝ) where
  level : ℕ
  coeff : Finset.range (level+1) → ℝ → ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  normalized : ∀ j y, coeff j 0 y = 1
  analytic_neighborhood : ∀ j z, z ∈ Metric.closedBall (0:ℝ × ℝ) radius →
    AnalyticAt ℝ (fun q : ℝ × ℝ => coeff j q.1 q.2) z
  identity : ∀ x y : ℝ, |x| ≤ radius → |y| ≤ radius → ∀ k : Fin d,
    f x (y+p) k = ∑ j : Finset.range (level+1), x^j.1*coeff j x y*
      ordinaryTaylorCoeffDot (fun t => f t (y+p) k) j.1

theorem oneParamWeightedChart_exists_dot {d : ℕ} (f : ℝ → ℝ → Fin d → ℝ)
    (p : ℝ) (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 k) (0,p)) :
    Nonempty (OneParamWeightedChartDot f p) := by
  let F := fun x y => f x (y+p)
  have hF (k : Fin d) : AnalyticAt ℝ (fun z : ℝ × ℝ => F z.1 z.2 k) 0 := by
    let L := fun z : ℝ × ℝ => z+(0,p)
    have hL : AnalyticAt ℝ L 0 := analyticAt_id.add analyticAt_const
    have h : AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 k) (L 0) := by
      simpa only [L,zero_add] using hf k
    simpa only [Function.comp_def,L,F,Prod.fst_add,Prod.snd_add,add_zero] using h.comp hL
  obtain ⟨N,c,hc,hc0,ρ,hρ,heq⟩ := oneParamTimeWeighted_finite_original_dot F hF
  have hLocal : ∀ᶠ z in 𝓝 (0:ℝ × ℝ), ∀ j : Finset.range (N+1),
      AnalyticAt ℝ (fun q : ℝ × ℝ => c j q.1 q.2) z :=
    Filter.eventually_all.mpr (fun j => (hc j).eventually_analyticAt)
  obtain ⟨R,hR,hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hLocal
  let r := min ρ R
  have hr : 0 < r := lt_min hρ hR
  refine ⟨⟨N,c,r,hr,hc0,?_,?_⟩⟩
  · intro j z hz
    exact hBall (Metric.closedBall_subset_closedBall (min_le_right ρ R) hz) j
  · intro x y hx hy k
    exact heq x y (hx.trans (min_le_left ρ R)) (hy.trans (min_le_left ρ R)) k

/-- On the fixed smaller closed chart, a single finite bound for each
ordinary derivative order covers all the finitely many analytic factors.
The neighborhood does not shrink when a derivative order is requested. -/
theorem oneParamWeightedChart_jets_dot {d : ℕ} {f : ℝ → ℝ → Fin d → ℝ} {p : ℝ}
    (C : OneParamWeightedChartDot f p) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j z, z ∈ Metric.closedBall (0:ℝ × ℝ) C.radius →
      ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => C.coeff j q.1 q.2) z‖ ≤ M := by
  classical
  have hEach (j : Finset.range (C.level+1)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0:ℝ × ℝ) C.radius,
        ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => C.coeff j q.1 q.2) z‖ ≤ M := by
    let h := fun z => ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => C.coeff j q.1 q.2) z‖
    have hCont : ContinuousOn h (Metric.closedBall (0:ℝ × ℝ) C.radius) := by
      intro z hz
      have ha := C.analytic_neighborhood j z hz
      have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => C.coeff j q.1 q.2) z := ha.contDiffAt
      exact (hd.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℝ × ℝ) C.radius).bddAbove_image hCont
    exact ⟨max 0 B,le_max_left _ _,fun z hz => (hB ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩
  let B (j : Finset.range (C.level+1)) := (hEach j).choose
  have hB (j : Finset.range (C.level+1)) :
      0 ≤ B j ∧ ∀ z ∈ Metric.closedBall (0:ℝ × ℝ) C.radius,
        ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => C.coeff j q.1 q.2) z‖ ≤ B j :=
    (hEach j).choose_spec
  refine ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => (hB j).1),?_⟩
  intro j z hz
  exact ((hB j).2 z hz).trans
    (Finset.single_le_sum (fun l _ => (hB l).1) (Finset.mem_univ j))

/-- Compact families with one real parameter have a finite chosen
collection of actual analytic coefficient charts, a common positive
time radius and all-order uniform bounds on the normalized coefficient
jets. The same finite original-family representation is valid for every
parameter in its selected chart, including rank drops. Empty compact
sets are included. This is analytic control, not an L² estimate. -/
theorem oneParamWeighted_compact_cover_dot {d : ℕ} (f : ℝ → ℝ → Fin d → ℝ)
    (K : Set ℝ) (hK : IsCompact K)
    (hf : ∀ p ∈ K, ∀ k, AnalyticAt ℝ (fun z : ℝ × ℝ => f z.1 z.2 k) (0,p)) :
    ∃ (C : ∀ p : K, OneParamWeightedChartDot f p.1) (S : Finset K) (r₀ : ℝ),
      0 < r₀ ∧ (∀ p ∈ S, r₀ ≤ (C p).radius/2) ∧
      (∀ u ∈ K, ∃ p ∈ S, |u-p.1| < (C p).radius/2 ∧
        ∀ x : ℝ, |x| ≤ r₀ → ∀ k : Fin d,
          f x u k = ∑ j : Finset.range ((C p).level+1),
            x^j.1*(C p).coeff j x (u-p.1)*
              ordinaryTaylorCoeffDot (fun t => f t u k) j.1) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ p ∈ S, ∀ j z, z ∈ Metric.closedBall (0:ℝ × ℝ) (C p).radius →
          ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (C p).coeff j q.1 q.2) z‖ ≤ M := by
  classical
  let C (p : K) : OneParamWeightedChartDot f p.1 :=
    Classical.choice (oneParamWeightedChart_exists_dot f p.1 (hf p.1 p.2))
  let U (p : K) := Metric.ball p.1 ((C p).radius/2)
  have hU : ∀ p : K, IsOpen (U p) := fun _ => Metric.isOpen_ball
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro u hu
    let p : K := ⟨u,hu⟩
    exact Set.mem_iUnion.mpr ⟨p,Metric.mem_ball_self (by have h := (C p).radius_pos; positivity)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hcover
  have hR : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ S, |t| ≤ (C p).radius/2 := by
    apply (Filter.eventually_all_finset S).mpr
    intro p _
    have hr : 0 < (C p).radius/2 := by have h := (C p).radius_pos; positivity
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
    have h : |t| < (C p).radius/2 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    exact h.le
  obtain ⟨r₀,hr₀,hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hR
  have hrLe (p : K) (hp : p ∈ S) : r₀ ≤ (C p).radius/2 := by
    have hb : r₀ ∈ Metric.closedBall (0:ℝ) r₀ := by
      simp [Metric.mem_closedBall,abs_of_pos hr₀]
    simpa only [abs_of_pos hr₀] using hrB hb p hp
  refine ⟨C,S,r₀,hr₀,hrLe,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,hpu⟩ := Set.mem_iUnion₂.mp (hS hu)
    have hdist : |u-p.1| < (C p).radius/2 := by
      simpa [U,Metric.mem_ball,Real.dist_eq] using hpu
    refine ⟨p,hp,hdist,?_⟩
    intro x hx k
    have hrad : (C p).radius/2 ≤ (C p).radius := by linarith [(C p).radius_pos]
    have heq := (C p).identity x (u-p.1)
      (hx.trans ((hrLe p hp).trans hrad)) (hdist.le.trans hrad) k
    simpa only [sub_add_cancel] using heq
  · intro n
    let B (p : K) := (oneParamWeightedChart_jets_dot (C p) n).choose
    have hB (p : K) : 0 ≤ B p ∧
        ∀ j z, z ∈ Metric.closedBall (0:ℝ × ℝ) (C p).radius →
          ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => (C p).coeff j q.1 q.2) z‖ ≤ B p :=
      (oneParamWeightedChart_jets_dot (C p) n).choose_spec
    refine ⟨∑ p ∈ S, B p,Finset.sum_nonneg (fun p _ => (hB p).1),?_⟩
    intro p hp j z hz
    exact ((hB p).2 j z hz).trans (Finset.single_le_sum (fun l _ => (hB l).1) hp)

#check OneParamWeightedChartDot
#print axioms OneParamWeightedChartDot
#check oneParamWeightedChart_exists_dot
#print axioms oneParamWeightedChart_exists_dot
#check oneParamWeightedChart_jets_dot
#print axioms oneParamWeightedChart_jets_dot
#check oneParamWeighted_compact_cover_dot
#print axioms oneParamWeighted_compact_cover_dot

end Wigner.Supplement51.Parametric
