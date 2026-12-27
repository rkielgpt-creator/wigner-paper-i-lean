module
public import WignerSupplementOneParameterBracketTableDot
public import WignerSupplementOneParameterCompactWeightedCoverDot
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

/-- A finite additional collection of original indices can be
expressed using the already selected graded bracket generators.
All these finitely many real analytic scalar representations hold
on one common actual parameter collar, inside the bracket collar.
No such uniform assertion is made for an infinite set of indices. -/
theorem oneParamBracket_finite_local_generation_dot {I J : Type*} {m : ℕ} [Fintype J]
    {p : ℝ} {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    (T : OneParamBracketTableDot p v d join) (leaf : J → I) :
    ∃ a : J → T.indices → ℝ → ℝ, ∃ r : ℝ,
      0 < r ∧ r ≤ T.radius ∧
      (∀ (j : J) (k : T.indices), d (leaf j) < d k.1 → a j k = 0) ∧
      (∀ (j : J) (k : T.indices), ∀ x ∈ Metric.closedBall p r, AnalyticAt ℝ (a j k) x) ∧
      ∀ j, ∀ x ∈ Metric.closedBall p r, ∀ l : Fin m,
        (∑ k : T.indices, a j k x*v k.1 x l) = v (leaf j) x l := by
  classical
  have hLeaf (j : J) : ∃ b : T.indices → ℝ → ℝ,
      (∀ k, AnalyticAt ℝ (b k) p) ∧
      (∀ k : T.indices, d (leaf j) < d k.1 → b k = 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ l : Fin m,
        (∑ k : T.indices, b k x*v k.1 x l) = v (leaf j) x l := by
    obtain ⟨U,hU,c,hc,heq⟩ := T.local_generates (leaf j)
    let b (k : I) (x : ℝ) : ℝ := if h : k ∈ U then c ⟨k,h⟩ x else 0
    have hUT : U ⊆ T.indices := fun k hk => (hU k hk).1
    have hIn (k : I) (hk : k ∈ U) : b k = c ⟨k,hk⟩ := by
      funext x
      simp [b,hk]
    have hOut (k : I) (hk : k ∉ U) : b k = 0 := by
      funext x
      simp [b,hk]
    refine ⟨fun k => b k.1,?_,?_,?_⟩
    · intro k
      change AnalyticAt ℝ (b k.1) p
      by_cases hk : k.1 ∈ U
      · rw [hIn k.1 hk]
        exact hc ⟨k.1,hk⟩
      · rw [hOut k.1 hk]
        exact analyticAt_const
    · intro k hk
      apply hOut
      intro hmem
      exact (not_le_of_gt hk) (hU k.1 hmem).2
    · filter_upwards [heq] with x hx
      intro l
      calc
        (∑ k : T.indices, b k.1 x*v k.1 x l) = ∑ k ∈ T.indices,b k x*v k x l :=
          Finset.sum_coe_sort T.indices (fun k => b k x*v k x l)
        _ = ∑ k ∈ U,b k x*v k x l := by
          symm
          apply Finset.sum_subset hUT
          intro k _ hk
          rw [hOut k hk]
          simp
        _ = ∑ k : U,b k.1 x*v k.1 x l :=
          (Finset.sum_coe_sort U (fun k => b k x*v k x l)).symm
        _ = ∑ k : U,c k x*v k.1 x l := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hIn k.1 k.2]
        _ = _ := hx l
  let a (j : J) := (hLeaf j).choose
  have ha (j : J) :
      (∀ k, AnalyticAt ℝ (a j k) p) ∧
      (∀ k : T.indices, d (leaf j) < d k.1 → a j k = 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ l : Fin m,
        (∑ k : T.indices, a j k x*v k.1 x l) = v (leaf j) x l :=
    (hLeaf j).choose_spec
  have hA : ∀ᶠ x in 𝓝 p, ∀ j k, AnalyticAt ℝ (a j k) x :=
    Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (fun k =>
      ((ha j).1 k).eventually_analyticAt))
  have hEq : ∀ᶠ x in 𝓝 p, ∀ j, ∀ l : Fin m,
      (∑ k : T.indices, a j k x*v k.1 x l) = v (leaf j) x l :=
    Filter.eventually_all.mpr (fun j => (ha j).2.2)
  obtain ⟨ρ,hρ,hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.and hEq)
  let r := min T.radius ρ
  have hr : 0 < r := lt_min T.radius_pos hρ
  refine ⟨a,r,hr,min_le_left _ _,fun j => (ha j).2.1,?_,?_⟩
  · intro j k x hx
    exact (hBall (Metric.closedBall_subset_closedBall (min_le_right T.radius ρ) hx)).1 j k
  · intro j x hx l
    exact (hBall (Metric.closedBall_subset_closedBall (min_le_right T.radius ρ) hx)).2 j l

section Body
variable {I : Type*} {m : ℕ} {p : ℝ}
    {v : I → ℝ → Fin m → ℝ} {d : I → ℕ} {join : I → I → I}
    {f : ℝ → ℝ → Fin m → ℝ}
    (T : OneParamBracketTableDot p v d join) (C : OneParamWeightedChartDot f p)
    (leaf : ℕ → I)
    (hleaf : ∀ j x l, v (leaf j) x l = ordinaryTaylorCoeffDot (fun t => f t x l) j)
    (hdegree : ∀ j, d (leaf j) = j+1)

include leaf hleaf hdegree in
/-- The actual whole left body, not merely its finite Taylor
polynomial, has a finite representation in the same scaled original
generators as the bracket table. The exact finite weighted analytic
expansion of the whole function supplies the time Taylor remainder.
The parameter-dependent change of generators is performed before
scaling, and all scale powers in the resulting coefficients are
nonnegative integers. -/
theorem oneParamWeightedChart_selected_normalized_body_dot :
    ∃ (r : ℝ) (b : T.indices → ℝ → ℝ → ℝ → ℝ),
      0 < r ∧ r ≤ T.radius ∧ r ≤ C.radius ∧
      (∀ δ ∈ Icc (0:ℝ) 1, ∀ t y : ℝ, |t| ≤ r → |y| ≤ r → ∀ l : Fin m,
        δ*f (δ*t) (y+p) l = ∑ k : T.indices, b k δ t y*(δ^(d k.1)*v k.1 (y+p) l)) ∧
      (∀ k : T.indices, ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) r,
        AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ k : T.indices, ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) r,
          ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x‖ ≤ M := by
  classical
  let J := ↥(Finset.range (C.level+1))
  obtain ⟨a,R,hR,hRT,hzero,ha,heq⟩ :=
    oneParamBracket_finite_local_generation_dot T (fun j : J => leaf j.1)
  let r := min R C.radius
  have hr : 0 < r := lt_min hR C.radius_pos
  have hrR : r ≤ R := min_le_left _ _
  have hrC : r ≤ C.radius := min_le_right _ _
  let b (k : T.indices) (δ t y : ℝ) :=
    ∑ j : J, δ^(j.1+1-d k.1)*t^j.1*C.coeff j (δ*t) y*a j k (y+p)
  have hParam : ∀ y : ℝ, |y| ≤ r → y+p ∈ Metric.closedBall p R := by
    intro y hy
    rw [Metric.mem_closedBall,Real.dist_eq,add_sub_cancel_right]
    exact hy.trans hrR
  have hTime : ∀ δ ∈ Icc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ r → |δ*t| ≤ C.radius := by
    intro δ hδ t ht
    rw [abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans (ht.trans hrC)
  have hIdentity : ∀ δ ∈ Icc (0:ℝ) 1, ∀ t y : ℝ, |t| ≤ r → |y| ≤ r → ∀ l : Fin m,
      δ*f (δ*t) (y+p) l = ∑ k : T.indices, b k δ t y*(δ^(d k.1)*v k.1 (y+p) l) := by
    intro δ hδ t y ht hy l
    have hmem := hParam y hy
    have hBody := C.identity (δ*t) y (hTime δ hδ t ht) (hy.trans hrC) l
    rw [hBody,Finset.mul_sum]
    calc
      _ = ∑ j : J, δ^(j.1+1)*t^j.1*C.coeff j (δ*t) y*v (leaf j.1) (y+p) l := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hleaf,mul_pow,pow_succ]
        ring
      _ = ∑ j : J, δ^(j.1+1)*t^j.1*C.coeff j (δ*t) y*
          (∑ k : T.indices,a j k (y+p)*v k.1 (y+p) l) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [heq j (y+p) hmem l]
      _ = ∑ j : J, ∑ k : T.indices,
          δ^(j.1+1)*t^j.1*C.coeff j (δ*t) y*(a j k (y+p)*v k.1 (y+p) l) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      _ = ∑ k : T.indices, ∑ j : J,
          δ^(j.1+1)*t^j.1*C.coeff j (δ*t) y*(a j k (y+p)*v k.1 (y+p) l) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        unfold b
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hk : d k.1 ≤ j.1+1
        · have hp : δ^(j.1+1-d k.1)*δ^(d k.1) = δ^(j.1+1) := by
            rw [←pow_add,Nat.sub_add_cancel hk]
          calc
            _ = (δ^(j.1+1-d k.1)*δ^(d k.1))*t^j.1*C.coeff j (δ*t) y*
                (a j k (y+p)*v k.1 (y+p) l) := by rw [hp]
            _ = _ := by ring
        · have hz : a j k = 0 := hzero j k (by rw [hdegree]; exact lt_of_not_ge hk)
          simp [hz]
  let P : Set (ℝ×(ℝ×ℝ)) := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) r
  have hAnal : ∀ k : T.indices, ∀ x ∈ P,
      AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x := by
    intro k x hx
    have hδ : x.1 ∈ Icc (0:ℝ) 1 := hx.1
    have hxy : x.2 ∈ Metric.closedBall (0:ℝ×ℝ) r := hx.2
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hxy
    have ht : |x.2.1| ≤ r := (max_le_iff.mp hxy).1
    have hy : |x.2.2| ≤ r := (max_le_iff.mp hxy).2
    have hmem := hParam x.2.2 hy
    have hBodyMem : (x.1*x.2.1,x.2.2) ∈ Metric.closedBall (0:ℝ×ℝ) C.radius := by
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (hTime x.1 hδ x.2.1 ht) (hy.trans hrC)
    let D : (ℝ×(ℝ×ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
    let Q : (ℝ×(ℝ×ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
    let Y : (ℝ×(ℝ×ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
    have hD : AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => z.1) x := D.analyticAt x
    have hQ : AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => z.2.1) x := Q.analyticAt x
    have hY : AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => z.2.2) x := Y.analyticAt x
    unfold b
    apply Finset.analyticAt_fun_sum
    intro j _
    have hcJ : AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => C.coeff j (z.1*z.2.1) z.2.2) x :=
      (C.analytic_neighborhood j _ hBodyMem).comp₂ (hD.mul hQ) hY
    have haJ : AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => a j k (z.2.2+p)) x :=
      (ha j k _ hmem).comp (f := fun z : ℝ×(ℝ×ℝ) => z.2.2+p) (x := x) (hY.add analyticAt_const)
    exact ((((hD.pow _).mul (hQ.pow _)).mul hcJ).mul haJ)
  refine ⟨r,b,hr,hrR.trans hRT,hrC,hIdentity,hAnal,?_⟩
  intro n
  have hP : IsCompact P := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hEach (k : T.indices) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ P,
        ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x‖ ≤ M := by
    let h := fun x => ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x‖
    have hc : ContinuousOn h P := by
      intro x hx
      have hd : ContDiffAt ℝ ∞ (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x :=
        (hAnal k x hx).contDiffAt
      exact (hd.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨M,hM⟩ := hP.bddAbove_image hc
    exact ⟨max 0 M,le_max_left _ _,fun x hx =>
      (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  let M (k : T.indices) := (hEach k).choose
  have hM (k : T.indices) : 0 ≤ M k ∧ ∀ x ∈ P,
      ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => b k z.1 z.2.1 z.2.2) x‖ ≤ M k :=
    (hEach k).choose_spec
  refine ⟨∑ k, M k,Finset.sum_nonneg (fun k _ => (hM k).1),?_⟩
  intro k x hx
  exact ((hM k).2 x hx).trans (Finset.single_le_sum (fun j _ => (hM j).1) (Finset.mem_univ k))

end Body

#check oneParamBracket_finite_local_generation_dot
#print axioms oneParamBracket_finite_local_generation_dot
#check oneParamWeightedChart_selected_normalized_body_dot
#print axioms oneParamWeightedChart_selected_normalized_body_dot

end Wigner.Supplement51.Parametric
