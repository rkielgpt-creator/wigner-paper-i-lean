module
public import OpposingRadialNorm

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

def testTensor (g : TubeAngularL2) : positiveEnergy →L[ℂ] PhysicalH 4 :=
  retainedPiTransfer.toContinuousLinearMap.comp ((cartesianLift g).comp positiveEnergy.subtypeL)

def ScalarModeTest (T : PhysOp 4) (ℓ : ℕ) (C : ℝ) : Prop :=
  ∀ v ∈ compactPositiveTests, ∀ f ∈ compactPositiveTests,
    ∃ z : ℂ, ‖z‖ ≤ C * (‖v‖ * ‖f‖) ∧ ∀ h g : TubeAngularL2,
    ⟪testTensor h v,T (testTensor (angularZonalProj ℓ g) f)⟫_ℂ =
      z * ⟪h,angularZonalProj ℓ g⟫_ℂ

theorem scalarModeTest_compress {T : PhysOp 4} {C : ℝ} (hC : 0 ≤ C) {ℓ : ℕ}
    (h : ScalarModeTest T ℓ C) :
    ∃ P : Operator ℝ, ‖P‖ ≤ C ∧
    ∀ v ∈ compactPositiveTests, ∀ f ∈ compactPositiveTests, ∀ h g : TubeAngularL2,
    ⟪testTensor h v,T (testTensor (angularZonalProj ℓ g) f)⟫_ℂ =
      ⟪(v:Data ℝ),P f⟫_ℂ * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  by_cases hx : ∃ a b : TubeAngularL2, ⟪a,angularZonalProj ℓ b⟫_ℂ ≠ 0
  · obtain ⟨a,b,hn⟩ := hx
    let μ := ⟪a,angularZonalProj ℓ b⟫_ℂ
    let Q := μ⁻¹ • (adjoint (testTensor a)).comp (T.comp (testTensor (angularZonalProj ℓ b)))
    have eq (v f : positiveEnergy) (z : ℂ)
        (hz : ⟪testTensor a v,T (testTensor (angularZonalProj ℓ b) f)⟫_ℂ = z * μ) :
        ⟪v,Q f⟫_ℂ = z := by
      change ⟪v,μ⁻¹ • (adjoint (testTensor a)) (T (testTensor (angularZonalProj ℓ b) f))⟫_ℂ = z
      refine (inner_smul_right (𝕜:=ℂ) v ((adjoint (testTensor a)) (T (testTensor (angularZonalProj ℓ b) f))) μ⁻¹).trans ?_
      rw [adjoint_inner_right,hz]
      rw [mul_comm z,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    have hQ : ‖Q‖ ≤ C := by
      apply compactPositiveTests_bound hC
      intro v hv f hf
      obtain ⟨z,hz,he⟩ := h v hv f hf
      rwa [eq v f z (he a b)]
    refine ⟨fullRadial Q,(fullRadial_norm Q).trans hQ,?_⟩
    intro v hv f hf h' g
    obtain ⟨z,_,he⟩ := h v hv f hf
    rw [he,fullRadial_apply]
    exact congrArg (· * ⟪h',angularZonalProj ℓ g⟫_ℂ) (eq v f z (he a b)).symm
  · refine ⟨0,by simpa using hC,?_⟩
    intro v hv f hf a b
    obtain ⟨z,_,he⟩ := h v hv f hf
    have hz : ⟪a,angularZonalProj ℓ b⟫_ℂ = 0 := by
      by_contra hn
      exact hx ⟨a,b,hn⟩
    rw [he,hz,mul_zero,mul_zero]

#print axioms scalarModeTest_compress
end Wigner.Opposing.Tube
