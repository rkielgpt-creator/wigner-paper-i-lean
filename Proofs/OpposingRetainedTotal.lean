module
public import OpposingRetainedExpansion
public import OpposingRetainedOperator
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! Uniqueness of physical operators tested only on smooth, compactly
supported positive energy factors and projected angular data. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four scaler)
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap ContDiff

theorem retained_radial_test_zero (x : positiveEnergy)
    (hx : ∀ v : 𝓢(ℝ,ℂ), HasCompactSupport (v:ℝ → ℂ) → (∀ u, u ≤ 0 → v u = 0) →
      ⟪v.toLp 2 volume,(x : Data ℝ)⟫_ℂ = 0) : x = 0 := by
  have hi := (Lp.memLp (x:Data ℝ)).locallyIntegrable (by simp)
  have hz : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioi (0:ℝ) → (x:Data ℝ) u = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn _)
    intro g hg hc hs
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    let v := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    have hp (u : ℝ) (hu : u ≤ 0) : v u = 0 := by
      have he : g u = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => (not_lt.mpr hu) (hs h))
      change (g u : ℂ) = 0
      rw [he,Complex.ofReal_zero]
    rw [← hx v hc' hp,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [v.coeFn_toLp two_ne_zero volume] with u hu
    rw [hu,RCLike.inner_apply',Complex.real_smul]
    change _ = (starRingEnd ℂ) (g u : ℂ) * _
    rw [Complex.conj_ofReal]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hz,positiveEnergy_ae x,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u hu hv hw
  exact ((le_or_gt u 0).elim hv hu).trans hw.symm

theorem retained_physical_test_zero (x : PhysicalH 4)
    (hx : ∀ l g (v : 𝓢(ℝ,ℂ)), HasCompactSupport (v:ℝ → ℂ) →
      (∀ u, u ≤ 0 → v u = 0) →
      ⟪retainedPhysicalTensor (angularZonalProj l g) (v.toLp 2 volume),x⟫_ℂ = 0) : x = 0 := by
  let y := scaler 4 one_pos x
  have hz (i : HarmonicLabel) : modeCoeff harmonicCopy y i = 0 := by
    apply retained_radial_test_zero
    intro v hv hp
    let z : positiveEnergy := ⟨v.toLp 2 volume,retained_test_positive v hp⟩
    have he := hx i.1 (harmonicVector i) v hv hp
    rw [harmonicVector_fixed,← (scaler 4 one_pos).inner_map_map,retained_tensor_scaler] at he
    change ⟪z,adjoint (harmonicCopy i).toContinuousLinearMap y⟫_ℂ = 0
    rw [adjoint_inner_right]
    exact he
  have hc (i : HarmonicLabel) : radialCoeff y i = 0 := by rw [radialCoeff,hz]; rfl
  have h := cartesian_expansion y
  simp only [hc,map_zero] at h
  exact (scaler 4 one_pos).injective ((h.unique hasSum_zero).trans (map_zero _).symm)

theorem retained_physical_operator_ext {S T : PhysOp 4}
    (h : ∀ (ℓ : ℕ) (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)),
      HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
      (∀ x, x ≤ 0 → v x = 0) → (∀ x, x ≤ 0 → f x = 0) →
      ⟪retainedPhysicalTensor h (v.toLp 2 volume),
        S (retainedPhysicalTensor (angularZonalProj ℓ g) (f.toLp 2 volume))⟫_ℂ =
      ⟪retainedPhysicalTensor h (v.toLp 2 volume),
        T (retainedPhysicalTensor (angularZonalProj ℓ g) (f.toLp 2 volume))⟫_ℂ) :
    S = T := by
  have he (l : ℕ) (g : TubeAngularL2) (f : 𝓢(ℝ,ℂ))
      (hf : HasCompactSupport (f:ℝ → ℂ)) (hp : ∀ u, u ≤ 0 → f u = 0) :
      S (retainedPhysicalTensor (angularZonalProj l g) (f.toLp 2 volume)) =
      T (retainedPhysicalTensor (angularZonalProj l g) (f.toLp 2 volume)) := by
    apply sub_eq_zero.mp
    apply retained_physical_test_zero
    intro k h' v hv hv'
    rw [inner_sub_right,h _ _ _ _ _ hv hf hv' hp,sub_self]
  apply adjoint.injective
  ext x : 1
  apply sub_eq_zero.mp
  apply retained_physical_test_zero
  intro l g f hf hp
  rw [inner_sub_right,adjoint_inner_right,adjoint_inner_right,he l g f hf hp,sub_self]

theorem RetainedWeylRealization.unique {e L : ℝ} {j : ℕ} {χTube ζ χI χH χg : ℝ → ℝ}
    {E : ℝ × ℝ → ℝ} {R l u : ℝ} {s t : Finset ℕ} {w : ℕ → Finset ℕ} {S T : PhysOp 4}
    (hS : RetainedWeylRealization e L j χTube ζ χI χH χg E R l u s t w S)
    (hT : RetainedWeylRealization e L j χTube ζ χI χH χg E R l u s t w T) : S = T := by
  apply retained_physical_operator_ext
  intro k h g v f hv hf hv' hf'
  exact (hS k h g v f hv hf hv' hf').trans (hT k h g v f hv hf hv' hf').symm

end Wigner.Opposing.Tube
