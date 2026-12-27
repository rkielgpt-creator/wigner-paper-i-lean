module
public import CarrierWholeLine
public import EndpointGeometry
public import EndpointCutoffAssembly
public import UnboundedAffine
public import UnboundedSpectralConclusion

@[expose] public section

/-! The two graph obstructions, the dilation classification, and the
operator conclusion of Paper I, Theorem 3.1. The only external theorem
used for the operator realization is the cited planar integral bound. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Wigner.Fock
open scoped Pointwise

theorem proper_interval_exclusion : ProperIntervalExclusion :=
  proper_interval_exclusion_of_left finiteLeftEndpointExclusion

theorem finite_index_iff_normal_form {K : Set ℂ}
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    IndexLE (complementRegionForm (R • K)) k ↔ unboundedNormalForm K :=
  unbounded_index_classification_smul proper_interval_exclusion whole_line_rigidity hc hi hu hR k

#print axioms proper_interval_exclusion
#print axioms finite_index_iff_normal_form
end Wigner.NegativeCorrection

namespace Wigner.PaperOneSpectral
open Set MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped Pointwise

def AffineSymplecticModel (K : Set ℂ) : Prop :=
  ∃ (A : ℂ ≃ₗ[ℝ] ℂ) (w : ℂ), LinearMap.det A.toLinearMap = 1 ∧
    ((∃ J : Set ℝ, (interior J).Nonempty ∧ Convex ℝ J ∧
      K =ᵐ[volume] {z : ℂ | (A z + w).re ∈ J}) ∨
     (∃ a b c : ℝ, 0 < a ∧ K =ᵐ[volume]
       {z : ℂ | a*(A z+w).re^2 + b*(A z+w).re + c ≤ (A z+w).im}))

theorem unbounded_spectral_alternative {K : Set ℂ} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) {A : WaveSpace →L[ℂ] WaveSpace}
    (ha : IsSelfAdjoint A) (hr : RepresentsIndicator (R • K) A) :
    (A ≤ 1 ↔ AffineSymplecticModel K) ∧
    (AffineSymplecticModel K → IsLUB (spectrum ℝ A) 1) ∧
    (¬ AffineSymplecticModel K ↔ ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) := by
  have hi' : (interior (R • K)).Nonempty := by
    rw [interior_smul₀ hR.ne']
    exact hi.smul_set
  have hu' : ¬ Bornology.IsBounded (R • K) := by
    intro hb
    apply hu
    have h := hb.smul₀ R⁻¹
    rwa [inv_smul_smul₀ hR.ne'] at h
  have he : unboundedNormalForm (R • K) ↔ AffineSymplecticModel K :=
    (unboundedNormalForm_smul_iff hR).trans unboundedNormalForm_iff_symplectic
  rw [← he]
  exact spectral_classification_of_graph_results proper_interval_exclusion whole_line_rigidity
    (hc.smul R) hi' hu' ha hr

#print axioms unbounded_spectral_alternative
end Wigner.PaperOneSpectral
