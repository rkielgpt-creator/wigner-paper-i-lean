module
public import OpposingRetainedTensorInner

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Flandrin.OpposingShell Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal
open Flandrin.OpposingCutoff.Small (Four)
open ContinuousLinearMap
open scoped InnerProductSpace

/-- A simultaneous Cartesian realization from uniformly bounded radial
operators. This is a single operator on all of four-dimensional L²;
the estimate does not sum the operator norms over harmonic degrees. -/
theorem retained_harmonic_operator {P : ℕ → Operator ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hP : ∀ ℓ, ‖P ℓ‖ ≤ C) :
    ∃ T : PhysOp 4, ‖T‖ ≤ C ∧
      ∀ (ℓ : ℕ) (h g : TubeAngularL2) (v f : positiveEnergy),
      ⟪retainedPhysicalTensor h v, T (retainedPhysicalTensor (angularZonalProj ℓ g) f)⟫_ℂ =
        ⟪(v : Data ℝ),P ℓ f⟫_ℂ * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  let D (i : HarmonicLabel) := positiveOp (P i.1)
  have hb (i : HarmonicLabel) : ‖D i‖ ≤ C := (positiveOp_norm _).trans (hP _)
  obtain ⟨S,hS,_,hact⟩ := modeCoeff_diagonal harmonicCopy_orthogonal hC hb
  have hdiag (ℓ : ℕ) (g : TubeAngularL2) (f : positiveEnergy) :
      S (cartesianLift (angularZonalProj ℓ g) f) =
        cartesianLift (angularZonalProj ℓ g) (P ℓ f) := by
    apply harmonicSpace_action S
    intro i
    let k : HarmonicLabel := ⟨ℓ,i⟩
    exact (hact k f).trans (radialIsometry_positiveOp _ _ _ _)
  let U := retainedPiTransfer.toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := retainedPiTransfer.norm_toContinuousLinearMap_le
  let T := U.comp (S.comp (adjoint U))
  have hT : ‖T‖ ≤ C := by
    calc
      _ ≤ ‖U‖ * ‖S.comp (adjoint U)‖ := U.opNorm_comp_le _
      _ ≤ 1 * (C*1) := mul_le_mul hU ((S.opNorm_comp_le _).trans
        (mul_le_mul hS ((adjoint.norm_map U).le.trans hU) (norm_nonneg _) hC))
          (norm_nonneg _) zero_le_one
      _ = C := by ring
  refine ⟨T,hT,?_⟩
  intro ℓ h g v f
  have hu (x : Data Four) : adjoint U (retainedPiTransfer x) = x :=
    congrArg (fun A : Operator Four => A x) retainedPiTransfer.adjoint_comp_self
  have hTF : T (retainedPhysicalTensor (angularZonalProj ℓ g) f) =
      retainedPhysicalTensor (angularZonalProj ℓ g) (P ℓ f) := by
    rw [retained_physical_tensor_transfer,retained_physical_tensor_transfer]
    unfold T
    rw [comp_apply,comp_apply,hu,hdiag]
    rfl
  rw [hTF,retained_tensor_inner _ _ _ _ (positiveEnergy_ae v)]

#print axioms retained_harmonic_operator
end Wigner.Opposing.Tube
