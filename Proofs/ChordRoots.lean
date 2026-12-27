module
public import ChordZeros
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

/-!
# Holomorphic dependence of the two chord endpoints

OUR-ADAPTATION of the planar chapter team's argument in Ryan Kielhorn's
Wigner project, `research/manuscript/planar/strip.tex` (`bp:continuation`)
at 917b7d15a144a88635255775a3778744661b182d. The discriminant is jointly
holomorphic. The disjoint disks about the two model endpoints identify
the local implicit functions without any continuity assumption on the labels.
-/

open Set Filter Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

/-- A unique simple zero in a fixed open set depends holomorphically on the
parameter. Only analyticity near the graph of the zero is needed. -/
private lemma analytic_unique_simple_zero {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    {D : ℂ → ℂ → ℂ} {r : ℂ → ℂ}
    (hD : ∀ t ∈ U, AnalyticAt ℂ (Function.uncurry D) (t, r t))
    (hr : ∀ t ∈ U, r t ∈ W)
    (hs : ∀ t ∈ U, deriv (D t) (r t) ≠ 0)
    (hz : ∀ t ∈ U, ∀ z ∈ W, D t z = 0 ↔ z = r t) :
    AnalyticOnNhd ℂ r U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  intro t ht
  have hd := (hD t ht).hasStrictFDerivAt
  have h₂ : HasFDerivAt (D t)
      (fderiv ℂ (Function.uncurry D) (t, r t) ∘L .inr ℂ ℂ ℂ) (r t) :=
    hd.hasFDerivAt.comp (r t) (hasFDerivAt_prodMk_right t (r t))
  have hi : (fderiv ℂ (Function.uncurry D) (t, r t) ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    ⟨_, (h₂.differentiableAt.hasDerivAt.hasFDerivAt_equiv (hs t ht)).unique h₂⟩
  have hφ := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi
  refine (hφ.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hw := (hd.tendsto_implicitFunctionOfProdDomain hi).eventually (hW.eventually_mem (hr t ht))
  filter_upwards [hU.eventually_mem ht, hw, hd.eventually_apply_implicitFunctionOfProdDomain hi]
    with u hu huW he
  exact ((hz u hu _ huW).mp (he.trans ((hz t ht _ (hr t ht)).mpr rfl))).symm

/-- The simple zeros of the continued discriminant are holomorphic in the
direction parameter. The unit disks specify their labels globally. -/
theorem analytic_endpoints {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {D : ℂ → ℂ → ℂ} {a b : ℂ → ℂ} {η : ℝ}
    (hD : AnalyticOnNhd ℂ (Function.uncurry D) (U ×ˢ V))
    (ha : ∀ t ∈ U, a t ∈ V ∧ ‖a t + 1‖ < 1)
    (hb : ∀ t ∈ U, b t ∈ V ∧ ‖b t - 1‖ < 1)
    (hc : ∀ t ∈ U, Continuation (D t) (a t) (b t) V η) :
    AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U := by
  have hl (t : ℂ) (ht : t ∈ U) : a t ∈ V ∩ ball (-1 : ℂ) 1 := by
    simpa only [mem_inter_iff, mem_ball, dist_eq_norm, sub_neg_eq_add] using ha t ht
  have hr (t : ℂ) (ht : t ∈ U) : b t ∈ V ∩ ball (1 : ℂ) 1 := by
    simpa only [mem_inter_iff, mem_ball, dist_eq_norm] using hb t ht
  have hsep : Disjoint (ball (-1 : ℂ) 1) (ball (1 : ℂ) 1) := by
    apply ball_disjoint_ball
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, one_add_one_eq_two]
    norm_num
  constructor
  · refine analytic_unique_simple_zero hU (hV.inter isOpen_ball) (D := D)
      (fun t ht => hD _ ⟨ht, (ha t ht).1⟩) hl (fun t ht => (hc t ht).simple_left) ?_
    intro t ht z hz
    rw [(hc t ht).zeros (subset_closure hz.1),
      or_iff_left (disjoint_iff_forall_ne.mp hsep hz.2 (hr t ht).2)]
  · refine analytic_unique_simple_zero hU (hV.inter isOpen_ball) (D := D)
      (fun t ht => hD _ ⟨ht, (hb t ht).1⟩) hr (fun t ht => (hc t ht).simple_right) ?_
    intro t ht z hz
    rw [(hc t ht).zeros (subset_closure hz.1),
      or_iff_right (disjoint_iff_forall_ne.mp hsep.symm hz.2 (hl t ht).2)]

#print axioms analytic_endpoints

end Wigner.Strip.Chord
