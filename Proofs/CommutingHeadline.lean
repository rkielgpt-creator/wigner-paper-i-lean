module
public import CommutingFinal
public import PhysicalCommutingCutFamily

@[expose] public section
namespace Flandrin
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace
noncomputable section
/-- Single physical statement, not a statement about a product of operators.
For any prescribed gain and roundness tolerance in each fixed d ≥ 5, the
actual indicator of the common-threshold intersection has a large positive
expectation on a unit Hermite product. In contrast the indicator of every
member represents a strict contraction; these contractions pairwise commute.
There is no bound here on the number of cuts. -/
theorem commuting_cut_instability (d : ℕ) (hd : 5 ≤ d) (M δ : ℝ) (hδ : 0 < δ) :
 ∃ R : ℝ, 0 < R ∧ ∃ S : Finset (Fin d → ℝ), S.Nonempty ∧
 (∀ v ∈ S, ∀ i, 0 < v i ∧ |v i - 1| < δ) ∧ IsCompact (⋂ v ∈ S, phaseCut v R) ∧
 (∃ B : {v : Fin d → ℝ // v ∈ S} → PhysicalH d →L[ℂ] PhysicalH d,
   (∀ v, 0 < ‖B v‖ ∧ ‖B v‖ < 1 ∧ ∀ f g : PhysicalH d,
    (∫ x in phaseCut v.1 R, wignerPhase f g x ∂phaseVolume d) = ⟪g, B v f⟫) ∧
   ∀ v w, (B v).comp (B w) = (B w).comp (B v)) ∧
 ∃ n : ℕ, let G := physicalHermite (fun _ : Fin d => n)
 ‖G‖ = 1 ∧ ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ M < ‖A‖ ∧
 M < (⟪G, A G⟫ : ℂ).re ∧ ∀ f g : PhysicalH d,
 (∫ x in ⋂ v ∈ S, phaseCut v R, wignerPhase f g x ∂phaseVolume d) = ⟪g, A f⟫ := by
 cases d with
 | zero => omega
 | succ d =>
   obtain ⟨R,hR,S,hS,hv,hK,hw⟩ := finite_near_commuting_intersection (d+1) hd M δ hδ
   exact ⟨R,hR,S,hS,hv,hK,physical_commuting_cut_family S R hR (fun v h i => (hv v h i).1),hw⟩
#print axioms commuting_cut_instability
end
end Flandrin