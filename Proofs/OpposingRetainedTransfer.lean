module
public import OpposingRetainedFinite

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingShell Wigner.PaperOneTrapasso

/-- Isometric change from Euclidean coordinates to the actual Weyl
positions, with no Jacobian scalar. -/
def retainedPiTransfer : Data (EuclideanSpace ℝ (Fin 4)) →ₗᵢ[ℂ] PhysicalH 4 :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (PiLp.volume_preserving_toLp (Fin 4))

theorem retained_physical_tensor_transfer (g : TubeAngularL2) (f : PhysicalKernelL2Dot) :
    retainedPhysicalTensor g f = retainedPiTransfer (cartesianLift g f) := by
  rfl

theorem retained_physical_field_transfer {ι : Type*} (I : Finset ι)
    (g : ι → TubeAngularL2) (f : ι → PhysicalKernelL2Dot) :
    retainedPhysicalField I g f = retainedPiTransfer (∑ i ∈ I, cartesianLift (g i) (f i)) := by
  simp only [retainedPhysicalField,retained_physical_tensor_transfer,map_sum]

theorem retained_physical_field_norm {ι : Type*} (I : Finset ι)
    (g : ι → TubeAngularL2) (f : ι → PhysicalKernelL2Dot) :
    ‖retainedPhysicalField I g f‖ = ‖∑ i ∈ I, cartesianLift (g i) (f i)‖ := by
  rw [retained_physical_field_transfer,LinearIsometry.norm_map]

#print axioms retained_physical_tensor_transfer
#print axioms retained_physical_field_transfer
#print axioms retained_physical_field_norm
end Wigner.Opposing.Tube
