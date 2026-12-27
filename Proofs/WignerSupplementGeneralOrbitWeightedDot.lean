module
public import WignerSupplementGeneralAbsoluteMaskDot

@[expose] public section

/-! The Hilbert-space step of general Supplement Lemma 5.1 from
its explicit local scalar estimate. Arbitrary Hilbert dimension
is handled by the already checked local_orbit_transfer, which
uses a countable set of participating basis coefficients only.
The local scalar bound itself is not proved in this module. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph Flandrin.InverseCutoff MeasureTheory Set
open scoped ComplexInnerProductSpace ContDiff SchwartzMap ENNReal BigOperators

variable {G H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [Mul G] [Nonempty G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform transfer of the actual modulated finite mask in one scale
ordering. The choice of the local radius precedes the entire derivative
budget. Each input vector and every character are arbitrary. -/
theorem general_ordered_orbit_from_scalar_dot
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Measurable g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v : H),
      ‖representationIntegralDot (maskMeasure s) π (maskMap s g r)
        (maskKernel s ψ χ a b r) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₀,hr₀,htr,h⟩ := hscalar
  refine ⟨r₀,hr₀,?_⟩
  intro J
  obtain ⟨C,hC,hC'⟩ := h J
  let M := C*√((μ T).toReal/(μ S).toReal)
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v
  have hψ' : ∀ p ∈ s, LocalBump (ψ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hψ p hp).localBump
  have hχ' : ∀ p ∈ s, LocalBump (χ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hχ p hp).localBump
  refine local_orbit_transfer μ (maskMeasure s) π (maskMap s g r)
    (maskKernel s ψ χ a b r) S T hS hT hS₀ hSfin hTfin hmul ?_
    hπ (maskMap_measurable s hg r) (maskKernel_integrable hψ' hχ' a b r)
    C hC (hC' r hr hrr s ψ χ hψ hχ a b) v
  intro h hh
  refine ae_of_all _ fun z hz => ?_
  have hsmall := maskArgs_small hr z.1
    (maskWeight_support (hψ' z.1 z.1.2) (hχ' z.1 z.1.2) a b r hz)
  exact htr h hh _ (by linarith [hsmall.1]) (by linarith [hsmall.2])

variable [BorelSpace G]

/-- Insert a fixed smooth amplitude in the general two-variable
representation by the actual Fourier L¹ expansion and modulation
shift. No matrix representation or finite Hilbert rank is imposed. -/
theorem general_ordered_orbit_weighted_pair_dot
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
        (ψ ∘ gapIndex) (χ ∘ gapIndex)
        (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := general_ordered_orbit_from_scalar_dot μ S T hS hT hS₀ hSfin hTfin
    π g hmul hπ hg.measurable hscalar
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨B,hB,hB'⟩ := h J
  obtain ⟨m,hm⟩ := paperSmoothAmplitude_schwartz_dot r₀ hr₀ A hA
  let D := ∫ ξ, ‖localFourierDensityDot m ξ‖
  have hD : 0 ≤ D := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v u
  have hψ' : ∀ p ∈ s, LocalBump (ψ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hψ p hp).localBump
  have hχ' : ∀ p ∈ s, LocalBump (χ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hχ p hp).localBump
  let q := maskMap s (id : ℝ × ℝ → ℝ × ℝ) r
  let k := fun z : MaskPoint s => maskKernel s ψ χ a b r z * ⟪v,π (g (q z)) u⟫
  have hq : Measurable q := maskMap_measurable s measurable_id r
  have hInt := orbit_integrable π hπ (maskMap_measurable s hg.measurable r)
    (maskKernel_integrable hψ' hχ' a b r) u
  have hk : Integrable k (maskMeasure s) := by
    apply ((innerSL ℂ v).integrable_comp hInt).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [innerSL_apply_apply,inner_smul_right,k,q,maskMap,id_eq]
  let _ : SFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  have hbnd (ξ : LocalFourierPlaneDot) :
      ‖∫ z, localDualCharacterDot ξ (q z)*k z ∂maskMeasure s‖ ≤ B*‖v‖*‖u‖ := by
    let a' := a+2*Real.pi*(WithLp.ofLp ξ).1
    let b' := b+2*Real.pi*(WithLp.ofLp ξ).2
    have hi := orbit_integrable π hπ (maskMap_measurable s hg.measurable r)
      (maskKernel_integrable hψ' hχ' a' b' r) u
    have he :
        (∫ z, localDualCharacterDot ξ (q z)*k z ∂maskMeasure s) =
        ⟪v,representationIntegralDot (maskMeasure s) π (maskMap s g r)
          (maskKernel s ψ χ a' b' r) u⟫ := by
      unfold representationIntegralDot
      change (∫ z, _ ∂maskMeasure s) = (innerSL ℂ v) (∫ z, _ ∂maskMeasure s)
      rw [← (innerSL ℂ v).integral_comp_comm hi]
      apply integral_congr_ae
      filter_upwards with z
      dsimp only [k,q,maskMap,id_eq,a',b',innerSL_apply_apply]
      rw [← mul_assoc,localMaskKernel_shift_dot,inner_smul_right]
    rw [he]
    calc
      _ ≤ ‖v‖ * ‖representationIntegralDot (maskMeasure s) π (maskMap s g r)
        (maskKernel s ψ χ a' b' r) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖*(B*‖u‖) := mul_le_mul_of_nonneg_left
        (hB' r hr hrr s ψ χ hψ hχ a' b' u) (norm_nonneg _)
      _ = _ := by ring
  have hFourier := localFourierInsertion_bound_dot (maskMeasure s) m q hq k hk
    (B*‖v‖*‖u‖) (by positivity) hbnd
  let f := fun p : ℝ × ℝ => A p * ⟪v,π (g p) u⟫
  have hf : Continuous f := hA.continuous.mul (continuous_const.inner ((hπ u).comp hg))
  have hi := paperOrderedMaskCoeff_integrable_dot s ψ χ f (paperDyadicBudgetDot J)
    a b r hψ' hχ' hf
  have he :
      (∫ z : MaskPoint s, m (WithLp.toLp 2 (q z)) * k z ∂maskMeasure s) =
      ∫ z : MaskPoint s, maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2) ∂maskMeasure s := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : maskKernel s ψ χ a b r z = 0
    · simp [hz,k]
    have hsmall := maskArgs_small hr z.1
      (maskWeight_support (hψ' z.1 z.1.2) (hχ' z.1 z.1.2) a b r hz)
    dsimp only [q,maskMap,id_eq,k,f]
    rw [hm _ (by linarith [hsmall.1]) (by linarith [hsmall.2])]
    ring
  rw [he,paperOrderedMaskCoeff_eq_array_dot s ψ χ f _ a b r hψ' hχ' hi] at hFourier
  exact hFourier.trans_eq (by dsimp [D]; ring)

#print axioms general_ordered_orbit_from_scalar_dot
#print axioms general_ordered_orbit_weighted_pair_dot
end Wigner.SupplementPV
