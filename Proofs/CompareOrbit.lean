module
public import LocalOrbitTransfer

@[expose] public section

/-! Local chart transfer when the target curve is known only on the
support of the kernel. The intertwining relation is imposed only there,
allowing a genuine local lift on a single symplectic chart. -/
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

variable {G P H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableSpace P] [Mul G] [CompleteSpace H]

omit [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem chart_orbit_window {ν : Measure P} {π : G → H ≃ₗᵢ[ℂ] H} {g : P → G} {K : P → ℂ}
    {T : Set G} (h : G) (v e : H) (U : P → H)
    (hT : ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T ∧ π (h*g p) v = π h (U p))
    (hInt : Integrable (fun p => K p • U p) ν) :
    localScalarTranslationDot ν g K (T.indicator (fun x => ⟪e,π x v⟫_ℂ)) h =
      ⟪e,π h ((∫ p, K p • U p ∂ν))⟫_ℂ := by
  unfold localScalarTranslationDot
  calc
    _ = ∫ p, (innerSL ℂ e) (π h (K p • U p)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hT] with p hp
      by_cases hk : K p = 0
      · simp [hk]
      rw [indicator_of_mem (hp hk).1,(hp hk).2,map_smul,innerSL_apply_apply,inner_smul_right]
    _ = _ := by
      have hInt' : Integrable (fun p => π h (K p • U p)) ν :=
        (π h).toLinearIsometry.toContinuousLinearMap.integrable_comp hInt
      rw [(innerSL ℂ e).integral_comp_comm hInt']
      exact congrArg (innerSL ℂ e) ((π h).toLinearIsometry.integral_comp_comm _)

/-- A single volume factor suffices for all translations in the window. -/
theorem chart_orbit_transfer [Nonempty G] (μ : Measure G) (ν : Measure P)
    (π : G → H ≃ₗᵢ[ℂ] H) (g : P → G) (K : P → ℂ)
    (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (v : H) (U : P → H)
    (htranslate : ∀ h ∈ S, ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T ∧ π (h*g p) v = π h (U p))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (hInt : Integrable (fun p => K p • U p) ν)
    (C : ℝ) (hC : 0 ≤ C)
    (hscalar : ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
      localL2MassDot (μ.restrict T) f ≠ ∞ →
      localL2MassDot (μ.restrict S) (localScalarTranslationDot ν g K f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f) :
    ‖(∫ p, K p • U p ∂ν)‖ ≤
      C * √((μ T).toReal/(μ S).toReal) * ‖v‖ := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ H
  let W := (∫ p, K p • U p ∂ν)
  let A : G → H := fun x => π x W
  let F : G → H := fun x => π x v
  obtain ⟨I,hI,hA⟩ := orbit_countable_support b (hπ W)
  obtain ⟨J,hJ,hF⟩ := orbit_countable_support b (hπ v)
  have key (i : ↥(I ∪ J)) :
      localL2MassDot (μ.restrict S) (fun x => ⟪b i,A x⟫_ℂ) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) (fun x => ⟪b i,F x⟫_ℂ) := by
    let f := T.indicator (fun x => ⟪b i,F x⟫_ℂ)
    have hm : Measurable f := (continuous_const.inner (hπ v)).measurable.indicator hT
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
        chart_orbit_window x v (b i) U (htranslate x hx) hInt
      rw [he]
    rw [hout,← hin]
    exact hscalar f hm hs hfin
  have h : localL2MassDot (μ.restrict S) A ≤
      ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) F := by
    rw [orbit_mass b (I ∪ J) (hI.union hJ) _ A (hπ W)
          (fun x => (hA x).trans subset_union_left),
        orbit_mass b (I ∪ J) (hI.union hJ) _ F (hπ v)
          (fun x => (hF x).trans subset_union_right),
        ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum key
  apply local_scalar_representation_transfer_norm_dot μ S T hS₀ hSfin hTfin C hC
  simpa only [localL2MassDot,A,F,LinearIsometryEquiv.norm_map,lintegral_const,
    Measure.restrict_apply_univ] using h

#print axioms chart_orbit_transfer
end Wigner.SupplementPV
