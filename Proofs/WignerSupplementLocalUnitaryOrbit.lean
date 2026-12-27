module
public import WignerSupplementLocalUnitaryWindows

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

variable {G P H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace P]
  [Mul G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem localUnitary_coefficient {ν : Measure P} {π : G → H ≃ₗᵢ[ℂ] H} {g : P → G} {K : P → ℂ}
    {ρ : G → H ≃ₗᵢ[ℂ] H} {T : Set G} (h : G)
    (hmul : ∀ᵐ p ∂ν, K p ≠ 0 → ∀ v, ρ (h*g p) v = ρ h (π (g p) v))
    (hT : ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T) (v e : H)
    (hInt : Integrable (fun p => K p • π (g p) v) ν) :
    localScalarTranslationDot ν g K (T.indicator (fun x => ⟪e,ρ x v⟫_ℂ)) h =
      ⟪e,ρ h (representationIntegralDot ν π g K v)⟫_ℂ := by
  unfold localScalarTranslationDot
  calc
    _ = ∫ p, (innerSL ℂ e) (ρ h (K p • π (g p) v)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hT,hmul] with p hp hm
      by_cases hk : K p = 0
      · simp [hk]
      rw [indicator_of_mem (hp hk),hm hk,map_smul,innerSL_apply_apply,inner_smul_right]
    _ = _ := by
      have hInt' : Integrable (fun p => ρ h (K p • π (g p) v)) ν :=
        (ρ h).toLinearIsometry.toContinuousLinearMap.integrable_comp hInt
      rw [(innerSL ℂ e).integral_comp_comm hInt']
      exact congrArg (innerSL ℂ e) ((ρ h).toLinearIsometry.integral_comp_comm _)

/-- Hilbert-space transfer on a positive part of a scalar window. The testing
field ρ may be a translate of π. Its intertwining law is needed only on
the support of the kernel and only for points of the smaller window. -/
theorem localUnitary_transfer [Nonempty G] (μ : Measure G) (ν : Measure P)
    (π : G → H ≃ₗᵢ[ℂ] H) (g : P → G) (K : P → ℂ)
    (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (S₀ : Set G) (hSS₀ : S ⊆ S₀) (ρ : G → H ≃ₗᵢ[ℂ] H)
    (hρ : ∀ v, Continuous (fun h => ρ h v))
    (hmul : ∀ h ∈ S, ∀ᵐ p ∂ν, K p ≠ 0 → ∀ v, ρ (h*g p) v = ρ h (π (g p) v))
    (htranslate : ∀ h ∈ S, ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Measurable g) (hK : Integrable K ν)
    (C : ℝ) (hC : 0 ≤ C)
    (hscalar : ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
      localL2MassDot (μ.restrict T) f ≠ ∞ →
      localL2MassDot (μ.restrict S₀) (localScalarTranslationDot ν g K f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f)
    (v : H) : ‖representationIntegralDot ν π g K v‖ ≤
      C * √((μ T).toReal/(μ S).toReal) * ‖v‖ := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ H
  let W := representationIntegralDot ν π g K v
  let A : G → H := fun x => ρ x W
  let F : G → H := fun x => ρ x v
  obtain ⟨I,hI,hA⟩ := orbit_countable_support b (hρ W)
  obtain ⟨J,hJ,hF⟩ := orbit_countable_support b (hρ v)
  have key (i : ↥(I ∪ J)) :
      localL2MassDot (μ.restrict S) (fun x => ⟪b i,A x⟫_ℂ) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) (fun x => ⟪b i,F x⟫_ℂ) := by
    let f := T.indicator (fun x => ⟪b i,F x⟫_ℂ)
    have hm : Measurable f := (continuous_const.inner (hρ v)).measurable.indicator hT
    have hs : Function.support f ⊆ T := by
      intro x hx
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hin : localL2MassDot (μ.restrict T) f =
        localL2MassDot (μ.restrict T) (fun x => ⟪b i,F x⟫_ℂ) := by
      unfold localL2MassDot
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT] with x hx
      rw [show f x = ⟪b i,F x⟫_ℂ from indicator_of_mem hx _]
    have hfin : localL2MassDot (μ.restrict T) f ≠ ∞ := by
      rw [hin]
      refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (‖v‖^2) * μ T) ?_
        (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTfin)))
      unfold localL2MassDot
      rw [← Measure.restrict_apply_univ (μ := μ) (s := T),← lintegral_const]
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [F,b.orthonormal.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) (b i) (F x)
    have hout : localL2MassDot (μ.restrict S) (fun x => ⟪b i,A x⟫_ℂ) =
        localL2MassDot (μ.restrict S) (localScalarTranslationDot ν g K f) := by
      unfold localL2MassDot
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have he : localScalarTranslationDot ν g K f x = ⟪b i,A x⟫_ℂ :=
        localUnitary_coefficient x (hmul x hx) (htranslate x hx) v (b i) (orbit_integrable π hπ hg hK v)
      rw [he]
    rw [hout,← hin]
    exact (lintegral_mono_set hSS₀).trans (hscalar f hm hs hfin)
  have h : localL2MassDot (μ.restrict S) A ≤
      ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) F := by
    rw [orbit_mass b (I ∪ J) (hI.union hJ) _ A (hρ W)
          (fun x => (hA x).trans subset_union_left),
        orbit_mass b (I ∪ J) (hI.union hJ) _ F (hρ v)
          (fun x => (hF x).trans subset_union_right),
        ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum key
  apply local_scalar_representation_transfer_norm_dot μ S T hS₀ hSfin hTfin C hC
  simpa only [localL2MassDot,A,F,LinearIsometryEquiv.norm_map,lintegral_const,
    Measure.restrict_apply_univ] using h

#print axioms localUnitary_coefficient
#print axioms localUnitary_transfer
end Wigner.SupplementPV
