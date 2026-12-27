module
public import WignerSupplementMultivariateActualParameterCoordinateExpansionDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each local expansion is exact on a closed real parameter/time box,
and its finitely many actual scalar coefficient functions are analytic on
a neighborhood of every point of that closed box. -/
structure PaperMultiLocalTimeExpansionDot (F : X→ℝ→E) (p : X) where
  radius : ℝ
  positive : 0<radius
  terms : List (((X×ℝ)→ℝ)×ℕ)
  coefficientAnalytic : ∀ a∈terms,AnalyticOnNhd ℝ a.1 (Metric.closedBall (p,0) radius)
  exactExpansion : ∀ (u : X) (t : ℝ),u∈Metric.closedBall p radius →
    t∈Metric.closedBall 0 radius →
    F u t=(terms.map (fun a => a.1 (u,t) • (t^a.2 • ordinaryTaylorCoeffDot (F u) a.2))).sum

theorem paperMultiFiniteAnalytic_joint_eventually_dot {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {I : Type*}
    (p : Z) (L : List ((Z→ℝ)×I)) (hL : ∀ a∈L,AnalyticAt ℝ a.1 p) :
    ∀ᶠ q in 𝓝 p,∀ a∈L,AnalyticAt ℝ a.1 q := by
  induction L with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons a L ih =>
      have ha := (hL a List.mem_cons_self).eventually_analyticAt
      have hTail := ih (fun b hb => hL b (List.mem_cons.mpr (Or.inr hb)))
      filter_upwards [ha,hTail] with q hq hqs
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hq
      · exact hqs b hb

/-- Actual arbitrary finite-dimensional real parameter and value spaces
have genuine fixed continuous linear coordinate bases; no parameter
dependent rank, invertibility or analytic division premise is assumed.
Shrink the actual local representation to a closed box contained in the
common analytic collar of the finitely many coefficient functions. -/
theorem paperMultiLocalTimeExpansion_exists_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (F : X→ℝ→E) (p : X) (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    Nonempty (PaperMultiLocalTimeExpansionDot F p) := by
  let eX : X ≃L[ℝ] (Fin (Module.finrank ℝ X)→ℝ) :=
    (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E)→ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨ρ,L,hρ,hL,hExpansion⟩ :=
    paperMultiActualParameterizedTime_finite_local_expansion_dot eX eE p F hF
  have hAna := paperMultiFiniteAnalytic_joint_eventually_dot (p,0) L hL
  obtain ⟨R,hR,hRA⟩ := Metric.mem_nhds_iff.mp hAna
  let c (u : X) := eX (u-p)
  have hc : Continuous c := eX.continuous.comp (continuous_id.sub continuous_const)
  have hc₀ : c p=0 := by simp [c]
  have htend : Tendsto c (𝓝 p) (𝓝 0) := hc₀ ▸ hc.continuousAt
  have hBall : ∀ᶠ u in 𝓝 p,c u∈Metric.ball 0 ρ :=
    htend.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨S,hS,hSC⟩ := Metric.mem_nhds_iff.mp hBall
  let η := min ρ (min R S)
  have hη : 0<η := lt_min hρ (lt_min hR hS)
  let r := η/2
  have hr : 0<r := div_pos hη (by norm_num)
  have hrη : r<η := by dsimp [r]; linarith
  have hrρ : r<ρ := hrη.trans_le (min_le_left _ _)
  have hrR : r<R := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrS : r<S := hrη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨r,hr,L,?_,?_⟩⟩
  · intro a ha q hq
    have hq' : q∈Metric.ball (p,0) R := lt_of_le_of_lt hq hrR
    exact hRA hq' a ha
  · intro u t hu ht
    have huS : u∈Metric.ball p S := lt_of_le_of_lt hu hrS
    have huρ : ‖eX (u-p)‖<ρ := by
      have hmem : c u ∈ Metric.ball 0 ρ := hSC huS
      simpa only [Metric.mem_ball,dist_zero_right,c] using hmem
    have htρ : ‖t‖<ρ := by
      simpa only [dist_zero_right] using lt_of_le_of_lt ht hrρ
    exact hExpansion u t huρ htρ

/-- True finite compact cover of an arbitrary finite-dimensional real
analytic parameter family, with one common positive time radius and
actual analytic coefficients on each same closed local box. The result
keeps original time Taylor coefficient functions even across rank drops.
No one-real-parameter PID assumption or uniform rank condition. -/
theorem paperMultiCompactParameter_finite_local_expansions_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (K : Set X) (hK : IsCompact K) (F : X→ℝ→E)
    (hF : ∀ p∈K,AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    ∃ (C : Finset K) (D : ∀ p : K,PaperMultiLocalTimeExpansionDot F p.1) (r : ℝ),
      0<r ∧ (∀ p∈C,r≤(D p).radius) ∧
      (∀ p∈C,IsCompact (Metric.closedBall (p.1,(0:ℝ)) (D p).radius)) ∧
      ∀ u∈K,∃ p∈C,u∈Metric.ball p.1 (D p).radius ∧
        ∀ t : ℝ,‖t‖≤r →
          F u t=((D p).terms.map
            (fun a => a.1 (u,t) • (t^a.2 • ordinaryTaylorCoeffDot (F u) a.2))).sum := by
  classical
  let D (p : K) := Classical.choice (paperMultiLocalTimeExpansion_exists_dot F p.1 (hF p.1 p.2))
  let U (p : K) := Metric.ball p.1 (D p).radius
  have hKU : K⊆⋃ p : K,U p := by
    intro u hu
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,Metric.mem_ball_self (D ⟨u,hu⟩).positive⟩
  obtain ⟨C,hCover⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hKU
  let T : Finset ℝ := insert 1 (C.image (fun p => (D p).radius))
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let r := T.min' hT
  have hr : 0<r := by
    have hm : r∈T := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]; norm_num
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp he
      exact hp ▸ (D p).positive
  have hR (p : K) (hp : p∈C) : r≤(D p).radius := Finset.min'_le T _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
  refine ⟨C,D,r,hr,hR,fun p _ => isCompact_closedBall _ _,?_⟩
  intro u hu
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hCover hu)
  obtain ⟨hpC,hpU⟩ := Set.mem_iUnion.mp hp
  refine ⟨p,hpC,hpU,?_⟩
  intro t ht
  have hu' : u∈Metric.closedBall p.1 (D p).radius := Metric.ball_subset_closedBall hpU
  have ht' : t∈Metric.closedBall (0:ℝ) (D p).radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using ht.trans (hR p hpC)
  exact (D p).exactExpansion u t hu' ht'

#check paperMultiFiniteAnalytic_joint_eventually_dot
#print axioms paperMultiFiniteAnalytic_joint_eventually_dot
#check paperMultiLocalTimeExpansion_exists_dot
#print axioms paperMultiLocalTimeExpansion_exists_dot
#check paperMultiCompactParameter_finite_local_expansions_dot
#print axioms paperMultiCompactParameter_finite_local_expansions_dot

end Wigner.SupplementPV.AnalyticGerms
