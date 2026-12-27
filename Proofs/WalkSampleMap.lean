module
public import WalkLaw

@[expose] public section

/-!
# Orthogonal transport of the independent walk samples
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 15-30 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

/-- Applying the same orthogonal map to the center and every sample gives the
joint law of independent uniform points in the image body. -/
theorem jointPoints_orthogonal {K : Set ℂ} (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℕ) :
    (jointPoints K k).map (fun p => (e p.1, fun i => e (p.2 i))) =
      jointPoints (e '' K) k := by
  have hm : MeasurableSet (e '' K) := (hk.image e.continuous).measurableSet
  have hv : volume (e '' K) = ENNReal.ofReal π := by
    rw [← e.measurePreserving.measure_preimage hm.nullMeasurableSet,
      Set.preimage_image_eq _ e.injective, hK]
  let _ := uniformPoint_prob hK
  let _ := uniformPoint_prob hv
  have hu : MeasurePreserving e (uniformPoint K) (uniformPoint (e '' K)) :=
    (e.measurePreserving.restrict_image_emb e.toHomeomorph.measurableEmbedding K).smul_measure
      (ENNReal.ofReal π⁻¹)
  have hs := measurePreserving_pi (fun _ : Fin k => uniformPoint K)
    (fun _ => uniformPoint (e '' K)) (f := fun _ => e) (fun _ => hu)
  exact (hu.prod hs).map_eq

#print axioms jointPoints_orthogonal
end Wigner.Walk
