module
public import WalkReflection
public import WalkSampleMap
public import WalkOrientation

@[expose] public section

/-!
# Orthogonal invariance of the physical walk coefficients
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 15-36 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

theorem walkCoeff_orthogonal {K : Set ℂ} (hk : IsCompact K)
    (hv : volume K = ENNReal.ofReal π) (e : ℂ ≃ₗᵢ[ℝ] ℂ) (k : ℕ) :
    walkCoeff (e '' K) k = walkCoeff K k := by
  have hm : Measurable (fun p => walkValue k (geometry k p).1 (geometry k p).2) := by
    have hg := (continuous_geometry k).measurable
    unfold walkValue phase
    fun_prop
  have he : Measurable (fun p : ℂ × (Fin k → ℂ) => (e p.1, fun i => e (p.2 i))) :=
    Continuous.measurable (by fun_prop)
  rw [walkCoeff_joint, walkCoeff_joint, ← jointPoints_orthogonal hk hv e k,
    integral_map he.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  dsimp only
  rcases geometry_orthogonal e k p with h | h
  · rw [h]
  · rw [h]
    exact walkValue_reflection _ _ _

#print axioms walkCoeff_orthogonal
end Wigner.Walk
