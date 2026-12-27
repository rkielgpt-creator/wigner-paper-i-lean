module
public import PaperOneTubeComplex

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff ComplexInnerProductSpace

/-- The two sublevels in Theorem 2.11 in the phase coordinates of the paper. -/
def opposingIntersection (d : ℕ) (ε R : ℝ) : Set (PhaseX d) :=
  {x | (∑ i, (((x i).1 + (ε/2)*(x i).2)^2 + (x i).2^2)) ≤ R ∧
       (∑ i, (((x i).1 - (ε/2)*(x i).2)^2 + (x i).2^2)) ≤ R}

theorem opposingIntersection_eq (d : ℕ) (ε R : ℝ) :
    opposingIntersection d ε R = paperCut ε R := by
  ext x
  change _ ↔ (paperQPlus ε x ≤ R ∧ paperQMinus ε x ≤ R)
  rw [paperQPlus_tilt,paperQMinus_tilt]
  simp only [opposingIntersection,mem_ofPred_eq,quadraticWindow,tiltPhase,one_mul,
    neg_mul,sub_eq_add_neg]

/-- Uniform bound for the Hilbert-space operator of the literal intersection
of the two quadratic sublevels, with the Wigner pairing for all L² inputs. -/
theorem intersection_from_two_estimates {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : Exterior.Pointwise ε) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ ‖A‖ ≤ C ∧
        ∀ F G : PhysicalH d,
          (∫ x in opposingIntersection d ε R, wignerPhase F G x ∂phaseVolume d) =
            ⟪G, A F⟫ := by
  intro d hd hd'
  obtain ⟨C,hC,h⟩ := upper_from_two_estimates he hMid hExt d hd hd'
  refine ⟨C,hC,?_⟩
  intro R hR
  refine ⟨paperCutOperator ε hR, paperCutOperator_selfadjoint_dot ε hR, h R hR, ?_⟩
  rw [opposingIntersection_eq]
  exact paperCutOperator_all_pair_dot ε hR

#print axioms opposingIntersection_eq
#print axioms intersection_from_two_estimates
end Flandrin.InverseCutoff
