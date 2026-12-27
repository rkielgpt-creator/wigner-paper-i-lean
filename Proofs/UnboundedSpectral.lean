module
public import UnboundedComplement
public import PaperOneSchwartzSpectralBridge
public import WignerMoments
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-! The spectral alternative for an actual planar indicator pairing.
The use of null measurability includes all boundary conventions. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped InnerProductSpace SchwartzMap

def RepresentsIndicator (K : Set ℂ) (A : WaveSpace →L[ℂ] WaveSpace) : Prop :=
  ∀ u v : 𝓢(ℝ, ℂ), (∫ z in K, wignerLp 1 (u.toLp 2) (v.toLp 2) z) =
    inner ℂ (v.toLp 2 (volume : Measure ℝ)) (A (u.toLp 2 (volume : Measure ℝ)))

theorem represents_indicator_compl {K : Set ℂ} (hc : Convex ℝ K)
    {A : WaveSpace →L[ℂ] WaveSpace} (hr : RepresentsIndicator K A)
    (u v : 𝓢(ℝ,ℂ)) :
    complementRegionForm K u v =
      inner ℂ (v.toLp 2 (volume : Measure ℝ)) ((1-A) (u.toLp 2 (volume : Measure ℝ))) := by
  rw [complementRegionForm_apply, setIntegral_compl₀ (hc.nullMeasurableSet volume)
    (plane_wigner_integrable one_pos u v),hr u v]
  simp_rw [wignerLp_schwartz]
  rw [wigner_total one_pos u v, ← inner_sub_right]
  rfl


theorem indicator_spectral_index {K : Set ℂ} (hc : Convex ℝ K)
    {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A) (hr : RepresentsIndicator K A) :
    (∀ k : ℕ, IndexLE (complementRegionForm K) k ↔
      Module.rank ℂ (aboveOneSpectralProjectionDot A).range ≤ (k : Cardinal)) ∧
    ((∀ k : ℕ, ¬ IndexLE (complementRegionForm K) k) ↔
      ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) ∧
    (IndexLE (complementRegionForm K) 0 ↔ A ≤ 1) :=
  paperOne_theoremThreeOne_spectralBridge_dot A ha (complementRegionForm K)
    (represents_indicator_compl hc hr)

#print axioms represents_indicator_compl
#print axioms indicator_spectral_index
end Wigner.PaperOneSpectral
