module
public import WignerSupplementLocalScalarTransferDot

@[expose] public section

/-! Scalar-to-representation transfer for arbitrary Hilbert spaces.
A dense sequence in the chart captures the countably many Hilbert
coordinates needed by both orbits. The translation condition is imposed
only on the support of the kernel. -/

noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

variable {G P H ι : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem orbit_countable_support [Nonempty G] (b : HilbertBasis ι ℂ H) {F : G → H}
    (hF : Continuous F) :
    ∃ I : Set ι, I.Countable ∧
      ∀ x : G, Function.support (fun i : ι => ‖⟪b i,F x⟫_ℂ‖^2) ⊆ I := by
  let I := ⋃ n : ℕ, Function.support (fun i : ι => ‖⟪b i,F (denseSeq G n)⟫_ℂ‖^2)
  refine ⟨I,countable_iUnion (fun n =>
    (b.summable_norm_inner_sq (F (denseSeq G n))).countable_support),?_⟩
  intro x i hi
  by_contra hn
  have h : (fun y => ‖⟪b i,F y⟫_ℂ‖^2) = fun _ => (0:ℝ) := by
    refine (denseRange_denseSeq G).equalizer
      ((continuous_const.inner hF).norm.pow 2) continuous_const ?_
    funext n
    by_contra hne
    exact hn (mem_iUnion.mpr ⟨n,hne⟩)
  exact hi (congrFun h x)

variable [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace P]

omit [SecondCountableTopology G] in
theorem orbit_mass (b : HilbertBasis ι ℂ H) (I : Set ι) (hI : I.Countable)
    (μ : Measure G) (F : G → H) (hF : Continuous F)
    (hsupp : ∀ x, Function.support (fun i : ι => ‖⟪b i,F x⟫_ℂ‖^2) ⊆ I) :
    localL2MassDot μ F = ∑' i : I, localL2MassDot μ
      (fun x => ⟪b i,F x⟫_ℂ) := by
  let : Countable I := hI.to_subtype
  have he (x : G) : ENNReal.ofReal (‖F x‖^2) =
      ∑' i : I, ENNReal.ofReal (‖⟪b i,F x⟫_ℂ‖^2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      (show Summable (fun i : I => ‖⟪b i,F x⟫_ℂ‖^2) from
        (b.summable_norm_inner_sq (F x)).subtype (· ∈ I)),
      tsum_subtype_eq_of_support_subset (hsupp x),b.tsum_norm_inner_sq]
  have hm (i : I) : AEMeasurable (fun x => ENNReal.ofReal (‖⟪b i,F x⟫_ℂ‖^2)) μ :=
    (continuous_const.inner hF).norm.measurable.pow_const 2 |>.ennreal_ofReal |>.aemeasurable
  unfold localL2MassDot
  simp_rw [he]
  exact lintegral_tsum hm

variable [Mul G] [CompleteSpace H]

omit [CompleteSpace H] [Mul G] in
theorem orbit_integrable {ν : Measure P} (π : G → H ≃ₗᵢ[ℂ] H)
    {g : P → G} {K : P → ℂ} (hπ : ∀ v, Continuous (fun h => π h v))
    (hg : Measurable g) (hK : Integrable K ν) (v : H) :
    Integrable (fun p => K p • π (g p) v) ν := by
  refine (hK.norm.mul_const ‖v‖).mono' (hK.aestronglyMeasurable.smul
    (((hπ v).stronglyMeasurable.comp_measurable hg).aestronglyMeasurable)) ?_
  exact ae_of_all _ fun p => by simp [norm_smul]

omit [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
theorem orbit_window {ν : Measure P} {π : G → H ≃ₗᵢ[ℂ] H} {g : P → G} {K : P → ℂ}
    (hmul : ∀ h k v, π (h*k) v = π h (π k v)) {T : Set G} (h : G)
    (hT : ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T) (v e : H)
    (hInt : Integrable (fun p => K p • π (g p) v) ν) :
    localScalarTranslationDot ν g K (T.indicator (fun x => ⟪e,π x v⟫_ℂ)) h =
      ⟪e,π h (representationIntegralDot ν π g K v)⟫_ℂ := by
  unfold localScalarTranslationDot
  calc
    _ = ∫ p, (innerSL ℂ e) (π h (K p • π (g p) v)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hT] with p hp
      by_cases hk : K p = 0
      · simp [hk]
      rw [indicator_of_mem (hp hk),hmul,map_smul,innerSL_apply_apply,inner_smul_right]
    _ = _ := by
      have hInt' : Integrable (fun p => π h (K p • π (g p) v)) ν :=
        (π h).toLinearIsometry.toContinuousLinearMap.integrable_comp hInt
      rw [(innerSL ℂ e).integral_comp_comm hInt']
      exact congrArg (innerSL ℂ e) ((π h).toLinearIsometry.integral_comp_comm _)

/-- Local scalar bounds pass to any strongly continuous unitary representation.
The volume factor involves the two fixed windows and is independent of the
kernel, the representation, the Hilbert dimension and the input vector. -/
theorem local_orbit_transfer [Nonempty G] (μ : Measure G) (ν : Measure P)
    (π : G → H ≃ₗᵢ[ℂ] H) (g : P → G) (K : P → ℂ)
    (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (htranslate : ∀ h ∈ S, ∀ᵐ p ∂ν, K p ≠ 0 → h*g p ∈ T)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Measurable g) (hK : Integrable K ν)
    (C : ℝ) (hC : 0 ≤ C)
    (hscalar : ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
      localL2MassDot (μ.restrict T) f ≠ ∞ →
      localL2MassDot (μ.restrict S) (localScalarTranslationDot ν g K f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f)
    (v : H) : ‖representationIntegralDot ν π g K v‖ ≤
      C * √((μ T).toReal/(μ S).toReal) * ‖v‖ := by
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ H
  let W := representationIntegralDot ν π g K v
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
        orbit_window hmul x (htranslate x hx) v (b i) (orbit_integrable π hπ hg hK v)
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

#print axioms orbit_countable_support
#print axioms orbit_mass
#print axioms orbit_window
#print axioms local_orbit_transfer
end Wigner.SupplementPV
