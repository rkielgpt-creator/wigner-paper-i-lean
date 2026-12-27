module
public import OpposingRetainedConclusion

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

def compactPositiveTests : Submodule ℂ positiveEnergy where
  carrier := {x | ∃ v : 𝓢(ℝ,ℂ), HasCompactSupport (v:ℝ → ℂ) ∧
    (∀ u, u ≤ 0 → v u = 0) ∧ v.toLp 2 volume = (x : Data ℝ)}
  zero_mem' := by
    refine ⟨0,HasCompactSupport.zero,fun _ _ => rfl,?_⟩
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_zero
  add_mem' := by
    rintro x y ⟨v,hv,hvp,he⟩ ⟨w,hw,hwp,he'⟩
    refine ⟨v+w,hv.add hw,fun u hu => ?_,?_⟩
    · change v u + w u = 0
      rw [hvp u hu,hwp u hu,add_zero]
    · exact ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add v w).trans (congrArg₂ (· + ·) he he')
  smul_mem' := by
    rintro c x ⟨v,hv,hvp,he⟩
    refine ⟨c • v,hv.smul_left (f:=fun _ => c),fun u hu => ?_,?_⟩
    · change c • v u = 0
      rw [hvp u hu,smul_zero]
    · exact ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c v).trans (congrArg (c • ·) he)

theorem compactPositiveTests_dense : Dense (compactPositiveTests : Set positiveEnergy) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro x hx
  apply retained_radial_test_zero
  intro v hv hvp
  let y : positiveEnergy := ⟨v.toLp 2 volume,retained_test_positive v hvp⟩
  have hy : y ∈ compactPositiveTests := ⟨v,hv,hvp,rfl⟩
  exact (Submodule.mem_orthogonal _ _).mp hx y (compactPositiveTests.le_topologicalClosure hy)

#print axioms compactPositiveTests_dense
end Wigner.Opposing.Tube
