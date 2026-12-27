module
public import UnboundedAlternative

@[expose] public section

/-! Theorem 3.1. The form classification uses no boundedness assumption.
For the operator formulation the external input is the diagonal integral
estimate of Trapasso, Theorem 1.1, applied to the one dilation in question. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open Set MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped Pointwise

theorem unbounded_form_alternative {K : Set ℂ} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    (IndexLE (complementRegionForm (R • K)) k ↔ AffineSymplecticModel K) ∧
    (AffineSymplecticModel K → IsLUB (unitSchwartzValues (R • K)) 1) := by
  refine ⟨(finite_index_iff_normal_form hc hi hu hR k).trans
    unboundedNormalForm_iff_symplectic, fun h => ?_⟩
  exact unboundedNormalForm_sharp ((unboundedNormalForm_smul_iff hR).mpr
    (unboundedNormalForm_iff_symplectic.mpr h))

theorem unbounded_operator_of_integral_bound {K : Set ℂ} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) (hb : QuadraticIntegralBound (R • K)) :
    ∃! A : WaveSpace →L[ℂ] WaveSpace, IsSelfAdjoint A ∧ RepresentsIndicator (R • K) A ∧
      (A ≤ 1 ↔ AffineSymplecticModel K) ∧
      (AffineSymplecticModel K → IsLUB (spectrum ℝ A) 1) ∧
      (¬ AffineSymplecticModel K ↔ ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) := by
  obtain ⟨A, ⟨ha,hr⟩,huniq⟩ := indicator_representative hb
  exact ⟨A, ⟨ha,hr,unbounded_spectral_alternative hc hi hu hR ha hr⟩,
    fun B hB => huniq B ⟨hB.1,hB.2.1⟩⟩

#print axioms unbounded_form_alternative
#print axioms unbounded_operator_of_integral_bound
end Wigner.PaperOneSpectral
