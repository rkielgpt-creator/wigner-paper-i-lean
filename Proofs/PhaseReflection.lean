module
public import WaveConj
public import ReflectedWigner
public import ConjSpectrum
public import WeylMasks

@[expose] public section

/-!
# Momentum reflection of the physical localization operator

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 42 at 241ff29d and 51e85f4e, using Account 5's physical weak pairing.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory
open scoped ComplexConjugate ENNReal

variable {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hm : MeasurableSet K) (hv : volume K ≠ ∞)

private theorem reflected_set (K : Set ℂ) : conj '' K = conj ⁻¹' K := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨conj z, hz, starRingEnd_self_apply z⟩

theorem reflected_measurable (hK : MeasurableSet K) : MeasurableSet (conj '' K) := by
  rw [reflected_set]
  exact hK.preimage reflection_preserving.measurable

include hm hv in
theorem reflected_finite : volume (conj '' K) ≠ ∞ := by
  rwa [reflected_set, reflection_preserving.measure_preimage hm.nullMeasurableSet]

theorem finiteMask_reflected (f : WaveSpace) :
    finiteMask hh (reflected_measurable hm) (reflected_finite hm hv) (waveConj f) =
      waveConj (finiteMask hh hm hv f) := by
  apply ext_inner_left ℂ
  intro g
  obtain ⟨g,rfl⟩ := waveConj_involutive.surjective g
  rw [waveConj_inner, finiteMask_inner, finiteMask_inner,
    reflection_preserving.setIntegral_image_emb Complex.conjLIE.toHomeomorph.measurableEmbedding,
    ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (wignerLp_reflected h f g _ _ (waveConj_ae f) (waveConj_ae g)))

theorem finite_spectrum_reflected :
    spectrum ℝ (finiteMask hh (reflected_measurable hm) (reflected_finite hm hv)) =
      spectrum ℝ (finiteMask hh hm hv) :=
  spectrum_antiunitary waveConj waveConj_involutive waveConj_add waveConj_smul waveConj_norm
    _ _ (finiteMask_reflected hh hm hv)

variable (hk : IsCompact K)

theorem localization_reflected (f : WaveSpace) :
    localization hh (hk.image Complex.continuous_conj) (waveConj f) =
      waveConj (localization hh hk f) := by
  rw [← finiteMask_eq_localization, ← finiteMask_eq_localization]
  exact finiteMask_reflected hh hk.measurableSet hk.measure_lt_top.ne f

theorem spectrum_reflected :
    spectrum ℝ (localization hh (hk.image Complex.continuous_conj)) =
      spectrum ℝ (localization hh hk) := by
  rw [← finiteMask_eq_localization, ← finiteMask_eq_localization]
  exact finite_spectrum_reflected hh hk.measurableSet hk.measure_lt_top.ne

#print axioms finiteMask_reflected
#print axioms finite_spectrum_reflected
#print axioms localization_reflected
#print axioms spectrum_reflected
end Wigner.Walk
