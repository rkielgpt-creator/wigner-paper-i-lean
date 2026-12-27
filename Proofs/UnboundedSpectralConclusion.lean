module
public import UnboundedClassification
public import UnboundedRepresentative
public import WalkRayleigh

@[expose] public section

/-! Theorem 3.1. Combining the geometric and spectral reductions.
The two hypotheses on graphs and the cited planar bound are explicit. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open MeasureTheory Wigner.NegativeCorrection Wigner.Fock
open scoped SchwartzMap InnerProductSpace

variable {K : Set ℂ} {A : WaveSpace →L[ℂ] WaveSpace}

private theorem spectrum_le_of_operator_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (ha : IsSelfAdjoint T)
    (hle : T ≤ 1) : ∀ x ∈ spectrum ℝ T, x ≤ 1 :=
  (le_algebraMap_iff_spectrum_le ha).mp (by simpa using hle)

theorem spectral_edge_one (ha : IsSelfAdjoint A) (hr : RepresentsIndicator K A)
    (hle : A ≤ 1) (hs : IsLUB (unitSchwartzValues K) 1) :
    IsLUB (spectrum ℝ A) 1 := by
  constructor
  · exact fun x hx => spectrum_le_of_operator_le ha hle x hx
  · intro b hb
    apply hs.2
    rintro _ ⟨u,hu,rfl⟩
    rw [hr u u]
    exact Wigner.Walk.rayleigh_le_upper ha (fun _ hx => hb hx) hu

theorem spectral_classification_of_graph_results
    (hproper : ProperIntervalExclusion) (hfull : WholeLineRigidity)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    (ha : IsSelfAdjoint A) (hr : RepresentsIndicator K A) :
    (A ≤ 1 ↔ unboundedNormalForm K) ∧
    (unboundedNormalForm K → IsLUB (spectrum ℝ A) 1) ∧
    (¬ unboundedNormalForm K ↔ ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) := by
  obtain ⟨_,hinf,hzero⟩ := indicator_spectral_index hc ha hr
  have he := unbounded_index_classification hproper hfull hc hi hu
  have hz := hzero.symm.trans (he 0)
  refine ⟨hz,fun hn => spectral_edge_one ha hr (hz.mpr hn) (unboundedNormalForm_sharp hn),?_⟩
  exact Iff.trans ⟨fun h k hk => h ((he k).mp hk), fun h hn => h 0 ((he 0).mpr hn)⟩ hinf

#print axioms spectral_edge_one
#print axioms spectral_classification_of_graph_results
end Wigner.PaperOneSpectral
