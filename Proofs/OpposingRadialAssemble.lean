module
public import OpposingRadialCompression

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

/-- Uniform scalar bounds on positive compact test functions imply
the physical bound, with no loss from adding the harmonic spaces. -/
theorem physical_of_scalar_tests {T : PhysOp 4} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ℓ, ScalarModeTest T ℓ C) : ‖T‖ ≤ C := by
  choose P hP he using (fun ℓ => scalarModeTest_compress hC (h ℓ))
  obtain ⟨S,hS,hs⟩ := retained_harmonic_operator hC hP
  have hT : T = S := by
    apply retained_physical_operator_ext
    intro ℓ a b v f hv hf hvp hfp
    let V : positiveEnergy := ⟨_,retained_test_positive v hvp⟩
    let F : positiveEnergy := ⟨_,retained_test_positive f hfp⟩
    have hv' : V ∈ compactPositiveTests := ⟨v,hv,hvp,rfl⟩
    have hf' : F ∈ compactPositiveTests := ⟨f,hf,hfp,rfl⟩
    exact (he ℓ V hv' F hf' a b).trans (hs ℓ a b V F).symm
  exact hT ▸ hS

#print axioms physical_of_scalar_tests
end Wigner.Opposing.Tube
