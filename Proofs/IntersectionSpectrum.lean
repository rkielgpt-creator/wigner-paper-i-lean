module
public import CommutingHeadline
public import OpposingLargeLevel
public import EuclideanJets

@[expose] public section

/-!
# Positive spectral edges for the two intersection constructions

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I,
`intersections.tex` 30–40 and 50–65. We apply the variational inequality
from the frozen `EuclideanJets` to the physical witnesses of
`CommutingHeadline` and `OpposingSchwartz`. The latter is taken at an
arbitrarily large quadratic level using `OpposingLargeLevel`.
-/

namespace Flandrin
open MeasureTheory
open scoped ComplexInnerProductSpace

/-- A finite family of commuting strict contractions whose intersection
has positive spectral edge above `M`, witnessed by one repeated mode. -/
theorem commuting_cut_spectrum (d : ℕ) (hd : 5 ≤ d) (M δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∃ S : Finset (Fin d → ℝ), S.Nonempty ∧
      (∀ v ∈ S, ∀ i, 0 < v i ∧ |v i - 1| < δ) ∧ IsCompact (⋂ v ∈ S, phaseCut v R) ∧
      (∃ B : {v : Fin d → ℝ // v ∈ S} → PhysicalH d →L[ℂ] PhysicalH d,
        (∀ v, 0 < ‖B v‖ ∧ ‖B v‖ < 1 ∧ ∀ f g : PhysicalH d,
          (∫ x in phaseCut v.1 R, wignerPhase f g x ∂phaseVolume d) = ⟪g, B v f⟫) ∧
        ∀ v w, (B v).comp (B w) = (B w).comp (B v)) ∧
      ∃ n : ℕ, let G := physicalHermite (fun _ : Fin d => n)
      ‖G‖ = 1 ∧ ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ M < ‖A‖ ∧
        M < sSup (spectrum ℝ A) ∧ M < (⟪G, A G⟫ : ℂ).re ∧ ∀ f g : PhysicalH d,
        (∫ x in ⋂ v ∈ S, phaseCut v R, wignerPhase f g x ∂phaseVolume d) = ⟪g, A f⟫ := by
  obtain ⟨R, hR, S, hS, hv, hK, hB, n, hG, A, hA, hn, hg, hp⟩ :=
    commuting_cut_instability d hd M δ hδ
  exact ⟨R, hR, S, hS, hv, hK, hB, n, hG, A, hA, hn,
    spectrum_upper_of_rayleigh A hA _ hG hg, hg, hp⟩

/-- The quantified positive limsup for the fixed opposing pair. The real
spectral edge and the Schwartz integral exceed `M` at the same level. -/
theorem opposing_spectrum_large_level (d : ℕ) (hd : 5 ≤ d) {e : ℝ}
    (he : 0 < e) (M R₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ < R ∧
      let E : Set (PhaseX d) := {x | shearS (1 + e ^ 2 / 4) x + e * |shearT x| ≤ R}
      ∃ L : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint L ∧ M < ‖L‖ ∧
        M < sSup (spectrum ℝ L) ∧
        (∀ F G : PhysicalH d, (∫ x in E, wignerPhase F G x ∂phaseVolume d) = ⟪G, L F⟫) ∧
        ∃ f : SchwartzMap (Fin d → ℝ) ℂ, ‖f.toLp 2 volume‖ = 1 ∧
          (∫ y, ‖f y‖ ^ 2) = 1 ∧
          IntegrableOn (fun x => wignerN f f (qCoord x) (pCoord x)) E (phaseVolume d) ∧
          (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d) =
            ⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ ∧
          M < (⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ : ℂ).re ∧
          M < (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d).re := by
  obtain ⟨R, hR, hlarge, L, hL, hn, hp, f, hf, hsq, hi, heq, hg, hw⟩ :=
    opposing_schwartz_large_level d hd he M R₀
  exact ⟨R, hR, hlarge, L, hL, hn, spectrum_upper_of_rayleigh L hL _ hf hg,
    hp, f, hf, hsq, hi, heq, hg, hw⟩

#print axioms commuting_cut_spectrum
#print axioms opposing_spectrum_large_level
end Flandrin
