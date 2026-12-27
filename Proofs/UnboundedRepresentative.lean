module
public import UnboundedSpectral
public import PaperOneDenseHermitianRepresentation

@[expose] public section

/-! How the planar Wigner integral bound enters Theorem 3.1.
The hypothesis is stated for a single set on Schwartz space.
Polarization, bounded extension, and uniqueness are conclusions. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap InnerProductSpace

def QuadraticIntegralBound (K : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(ℝ,ℂ),
    ‖∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
      C * ‖u.toLp 2 (volume : Measure ℝ)‖^2

theorem indicator_representative {K : Set ℂ} (hb : QuadraticIntegralBound K) :
    ∃! A : WaveSpace →L[ℂ] WaveSpace, IsSelfAdjoint A ∧ RepresentsIndicator K A := by
  obtain ⟨C,hC,hq⟩ := hb
  let B := complementRegionForm Kᶜ
  have he (u v : 𝓢(ℝ,ℂ)) :
      B u v = ∫ z in K, wignerLp 1 (u.toLp 2) (v.toLp 2) z := by
    rw [show B = complementRegionForm Kᶜ from rfl, complementRegionForm_apply, compl_compl]
  have hu := denseHermitian_representation_of_quadratic_bound_dot paperOneSchwartzEmbeddingDot
    paperOneSchwartzEmbedding_injective_dot paperOneSchwartzEmbedding_dense_dot B
    (complementRegionForm_hermitian Kᶜ) C hC (fun u => by
      rw [he,paperOneSchwartzEmbedding_apply_dot]
      exact hq u)
  simpa only [he,paperOneSchwartzEmbedding_apply_dot,RepresentsIndicator] using hu

#print axioms indicator_representative
end Wigner.PaperOneSpectral
