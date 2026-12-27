module
public import CompareProfiles

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}

variable {G E : Type*} [MeasurableSpace G] [MeasurableSpace E]

/-- The first projection multiplies the mass by the second volume.
The lower-integral formulation also covers outputs before measurability
of the operator has been established. -/
theorem projection_mass (μ : Measure G) (ν : Measure E) [SFinite ν]
    (hn : ν univ ≠ ∞) (f : G → ℝ≥0∞) :
    (∫⁻ z : G × E, f z.1 ∂μ.prod ν) = (∫⁻ x, f x ∂μ) * ν univ := by
  refine le_antisymm ?_ ?_
  · apply (lintegral_prod_le _).trans
    simp only [lintegral_const]
    exact (lintegral_mul_const' _ _ hn).le
  · obtain ⟨g,hg,hle,he⟩ := exists_measurable_le_lintegral_eq μ f
    apply le_trans _ (lintegral_mono (μ := μ.prod ν) (show
      (fun z : G × E => g z.1) ≤ fun z => f z.1 from fun z => hle z.1))
    rw [lintegral_prod (fun z : G × E => g z.1) (hg.comp measurable_fst).aemeasurable]
    simp only [lintegral_const,lintegral_mul_const _ hg]
    exact le_of_eq (congrArg (fun a => a * ν univ) he)

theorem window_mass (μ : Measure G) [SFinite μ] (ν : Measure E) [SFinite ν]
    {B : Set E} (hB : MeasurableSet B) (hn : ν B ≠ ∞)
    {f : G → ℂ} {F : G × E → ℂ}
    (he : ∀ z : G × E, z.2 ∈ B → ‖F z‖ = ‖f z.1‖) :
    localL2MassDot (μ.prod (ν.restrict B)) F = localL2MassDot μ f * ν B := by
  change (∫⁻ z, ENNReal.ofReal (‖F z‖^2) ∂μ.prod (ν.restrict B)) = _
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖f z.1‖^2) ∂μ.prod (ν.restrict B) := by
      apply lintegral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν.restrict B)).ae (ae_restrict_mem hB)] with z hz
      rw [he z hz]
    _ = _ := by
      have hh := projection_mass μ (ν.restrict B) (by rwa [Measure.restrict_apply_univ])
        (fun x => ENNReal.ofReal (‖f x‖^2))
      rw [Measure.restrict_apply_univ] at hh
      exact hh

#print axioms window_mass
end Flandrin.Graph
