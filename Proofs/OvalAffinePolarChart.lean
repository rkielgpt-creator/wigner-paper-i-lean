module
public import OvalAngularPolar
public import OvalAngularPolarChart
public import OvalAffineExcess
public import OvalVacuumMoments

@[expose] public section

/-! Transport the regular analytic polar parametrization through the
normalizing affine map. Its image gives the entire local frontier. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock

variable {K : Set ℂ} {P w : ℂ} {t s d : ℝ} {r : ℝ → ℝ}

private def angularSqueezeCLM (s : ℝ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := phaseSqueeze s
    map_add' := by
      intro x y
      apply Complex.ext <;> simp [phaseSqueeze,mul_add]
    map_smul' := by
      intro c x
      apply Complex.ext <;> simp [phaseSqueeze] <;> ring
  }

/-- Affine transport preserves analytic regularity of a real parametrization. -/
theorem angular_affine_regular {p : ℝ → ℂ} {a : ℝ} (hs : 0 < s)
    (w : ℂ) (t : ℝ) (hp : AnalyticAt ℝ p a) (hd : deriv p a ≠ 0) :
    AnalyticAt ℝ (affinePhase w t s ∘ p) a ∧
    deriv (affinePhase w t s ∘ p) a ≠ 0 := by
  let L : ℂ →L[ℝ] ℂ :=
    (planeRotation t).toContinuousLinearEquiv.toContinuousLinearMap.comp (angularSqueezeCLM s)
  have hi : Function.Injective L := (planeRotation t).injective.comp (phaseSqueeze_injective hs)
  have hD : HasDerivAt (affinePhase w t s ∘ p) (L (deriv p a)) a :=
    (L.hasFDerivAt.comp_hasDerivAt a hp.differentiableAt.hasDerivAt).const_add w
  rw [hD.deriv]
  exact ⟨analyticAt_const.fun_add ((L.analyticAt _).comp hp), (map_ne_zero_iff L hi).mpr hd⟩

private theorem angular_affine_symm (hs : 0 < s) (w : ℂ) (t : ℝ) (P : ℂ) :
    AnalyticAt ℝ (affinePhaseHomeomorph hs w t).symm P := by
  have hsub : AnalyticAt ℝ (fun z : ℂ => z - w) P :=
    analyticAt_id.fun_sub analyticAt_const
  have hrot := ((planeRotation t).symm.toContinuousLinearEquiv.analyticAt _).comp hsub
  exact ((angularSqueezeCLM s⁻¹).analyticAt _).comp hrot

private theorem angular_chart_map {p : ℝ → ℂ} {θ : ℂ → ℝ}
    (hp : ContinuousAt p π) (he : p π = P)
    (hf : ∀ᶠ u in 𝓝 π, p u ∈ frontier K)
    (hθ : ContinuousAt θ P) (hθP : θ P = π)
    (hr : ∀ᶠ z in 𝓝[frontier K] P, p (θ z) = z) :
    map p (𝓝 π) = 𝓝[frontier K] P := by
  apply le_antisymm
  · exact tendsto_nhdsWithin_iff.mpr ⟨he ▸ hp.tendsto,hf⟩
  · have ht : Tendsto θ (𝓝[frontier K] P) (𝓝 π) := by
      rw [← hθP]
      exact hθ.continuousWithinAt
    apply le_map_iff.mpr
    intro W hW
    filter_upwards [ht hW,hr] with z hz hz'
    exact ⟨θ z,hz,hz'⟩

/-- The actual physical frontier near the prescribed contact is covered by
the regular analytic polar parametrization. The inverse parameter extends
real analytically to an ambient neighborhood of the physical point. -/
theorem angular_affine_polar_chart
    (hs : 0 < s) (hd : 0 < d) (hP : affinePhase w t s (-(d : ℂ)) = P)
    (hr : HasRadialMask (affinePhase w t s ⁻¹' K) r) (hrπ : r π = d)
    (han : AnalyticAt ℝ r π) :
    let p := fun u => affinePhase w t s (circleMap 0 (r u) u)
    p π = P ∧
      (∀ᶠ u in 𝓝 π, AnalyticAt ℝ p u ∧ deriv p u ≠ 0 ∧ p u ∈ frontier K) ∧
      map p (𝓝 π) = 𝓝[frontier K] P ∧
      ∃ θ : ℂ → ℝ, AnalyticAt ℝ θ P ∧ θ P = π ∧
        (∀ᶠ u in 𝓝 π, θ (p u) = u) ∧ (∀ᶠ z in 𝓝[frontier K] P, p (θ z) = z) := by
  let T := affinePhaseHomeomorph hs w t
  let q := fun u => circleMap 0 (r u) u
  let p := T ∘ q
  let θ := angularPolarAngle ∘ T.symm
  have h0 : 0 < r π := hrπ.symm ▸ hd
  have hp : p π = P := by
    change affinePhase w t s (circleMap 0 (r π) π) = P
    rw [hrπ,circleMap_zero,Complex.exp_pi_mul_I,mul_neg_one,hP]
  have hT : T.symm P = -(r π : ℂ) := by
    rw [hrπ,← hP]
    exact T.symm_apply_apply _
  have hreg : ∀ᶠ u in 𝓝 π, AnalyticAt ℝ p u ∧ deriv p u ≠ 0 ∧ p u ∈ frontier K := by
    filter_upwards [han.eventually_analyticAt,
      han.continuousAt.tendsto.eventually (lt_mem_nhds h0)] with u hu hu'
    obtain ⟨hA,hD⟩ := angular_polar_regular hu hu'
    obtain ⟨hA',hD'⟩ := angular_affine_regular hs w t hA hD
    refine ⟨hA',hD',?_⟩
    change q u ∈ T ⁻¹' frontier K
    rw [T.preimage_frontier]
    exact angular_polar_mem_frontier hu' hr.2
  obtain ⟨hα,hα0⟩ := angularPolarAngle_analytic h0
  have hθ : AnalyticAt ℝ θ P := by
    rw [← hT] at hα
    exact hα.comp (angular_affine_symm hs w t P)
  have hθP : θ P = π := by
    rw [show θ P = angularPolarAngle (T.symm P) from rfl,hT,hα0]
  obtain ⟨hl,hr'⟩ := angular_polar_chart hr.2 han h0
  have hleft : ∀ᶠ u in 𝓝 π, θ (p u) = u := by
    filter_upwards [hl] with u hu
    change angularPolarAngle (T.symm (T (q u))) = u
    rw [T.symm_apply_apply]
    exact hu
  have hlim : Tendsto T.symm (𝓝[frontier K] P) (𝓝[frontier (T ⁻¹' K)] (-(r π : ℂ))) := by
    rw [← hT,← T.preimage_frontier]
    refine tendsto_nhdsWithin_iff.mpr ⟨T.symm.continuous.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact show T (T.symm z) ∈ frontier K by rwa [T.apply_symm_apply]
  have hright : ∀ᶠ z in 𝓝[frontier K] P, p (θ z) = z := by
    filter_upwards [hlim.eventually hr'] with z hz
    exact (congrArg T hz).trans (T.apply_symm_apply z)
  have hmap := angular_chart_map hreg.self_of_nhds.1.continuousAt hp
    (hreg.mono fun _ h => h.2.2) hθ.continuousAt hθP hright
  exact ⟨hp,hreg,hmap,θ,hθ,hθP,hleft,hright⟩

#print axioms angular_affine_regular
#print axioms angular_affine_polar_chart
end Wigner.Oval
end
