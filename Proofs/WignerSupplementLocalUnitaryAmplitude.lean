module
public import WignerSupplementLocalUnitaryMask

@[expose] public section

/-! Insert a fixed smooth amplitude after local unitary transfer.
The Fourier and coordinate-swap arguments take as input only the two
ordered orbit estimates. Neither a group law nor a multiplication law
for the unitary map is needed after that point. -/

noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph Flandrin.InverseCutoff MeasureTheory Set
open scoped ComplexInnerProductSpace ContDiff SchwartzMap BigOperators

variable {G H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem localUnitary_weighted_pair
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hbound : LocalUnitaryMaskBound π g) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
        (ψ ∘ gapIndex) (χ ∘ gapIndex)
        (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := hbound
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

theorem localUnitary_half_pair
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hbound : LocalUnitaryMaskBound π g) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, p.1 ≤ p.2) →
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot s r a b ψ χ
        (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := localUnitary_weighted_pair π g hπ hg hbound
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨M,hM,h'⟩ := h J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hs hψ hχ a b v u
  have hψ' : ∀ p ∈ s.image gapIndex,
      PaperDyadicBumpDot J ((ψ ∘ absoluteOrderIndexDot) p) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simpa only [Function.comp_apply,paperAbsolute_gap_dot q (hs q hq)] using hψ q hq
  have hχ' : ∀ p ∈ s.image gapIndex,
      PaperDyadicBumpDot J ((χ ∘ absoluteOrderIndexDot) p) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simpa only [Function.comp_apply,paperAbsolute_gap_dot q (hs q hq)] using hχ q hq
  have hh := h' r hr hrr (s.image gapIndex) (ψ ∘ absoluteOrderIndexDot)
    (χ ∘ absoluteOrderIndexDot) hψ' hχ' a b v u
  rwa [paperArrayCoefficient_ordered_reindex_dot s hs] at hh

theorem localUnitary_pair
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hbound : LocalUnitaryMaskBound π g) (hbound' : LocalUnitaryMaskBound π (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot s r a b ψ χ (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤
        M*‖v‖*‖u‖ := by
  obtain ⟨r₁,hr₁,h₁⟩ := localUnitary_half_pair π g hπ hg hbound
  obtain ⟨r₂,hr₂,h₂⟩ := localUnitary_half_pair π (g ∘ Prod.swap) hπ
    (hg.comp (continuous_snd.prodMk continuous_fst)) hbound'
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro J A hA
  obtain ⟨M,hM,h⟩ := h₁ J A hA
  have hSwap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => A p.swap) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨N,hN,g'⟩ := h₂ J (fun p => A p.swap) hSwap
  refine ⟨M+N,add_nonneg hM hN,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v u
  let q := fun p : MaskIndex => p.1 ≤ p.2
  let s₁ := s.filter q
  let s₂ := s.filter fun p => ¬q p
  let f := fun p : ℝ × ℝ => A p * ⟪v,π (g p) u⟫
  have he : paperArrayCoefficientDot s r a b ψ χ f =
      paperArrayCoefficientDot s₁ r a b ψ χ f +
      paperArrayCoefficientDot s₂ r a b ψ χ f := by
    unfold paperArrayCoefficientDot s₁ s₂
    exact (Finset.sum_filter_add_sum_filter_not _ q _).symm
  have hsub₁ : s₁ ⊆ s := Finset.filter_subset _ _
  have hsub₂ : s₂ ⊆ s := Finset.filter_subset _ _
  have hs₁ : ∀ p ∈ s₁, p.1 ≤ p.2 := fun p hp => (Finset.mem_filter.mp hp).2
  have h1 := h r hr (hrr.trans (min_le_left _ _)) s₁ ψ χ hs₁
    (fun p hp => hψ p (hsub₁ hp)) (fun p hp => hχ p (hsub₁ hp)) a b v u
  have hs₂ : ∀ p ∈ s₂.image Prod.swap, p.1 ≤ p.2 := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
  have hψ₂ : ∀ p ∈ s₂.image Prod.swap, PaperDyadicBumpDot J ((χ ∘ Prod.swap) p) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Function.comp_apply,Prod.swap_swap] using hχ p (hsub₂ hp)
  have hχ₂ : ∀ p ∈ s₂.image Prod.swap, PaperDyadicBumpDot J ((ψ ∘ Prod.swap) p) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    simpa only [Function.comp_apply,Prod.swap_swap] using hψ p (hsub₂ hp)
  have h2 := g' r hr (hrr.trans (min_le_right _ _)) (s₂.image Prod.swap)
    (χ ∘ Prod.swap) (ψ ∘ Prod.swap) hs₂ hψ₂ hχ₂ b a v u
  change ‖paperArrayCoefficientDot s r a b ψ χ f‖ ≤ _
  rw [he,paperArrayCoefficient_swap_dot s₂ r a b ψ χ f]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem localUnitary_norm
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hbound : LocalUnitaryMaskBound π g) (hbound' : LocalUnitaryMaskBound π (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      ‖generalOrbitArrayVectorDot π g s r a b ψ χ A u‖ ≤ M*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := localUnitary_pair π g hπ hg hbound hbound'
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨M,hM,h'⟩ := h J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b u
  let w := generalOrbitArrayVectorDot π g s r a b ψ χ A u
  change ‖w‖ ≤ M*‖u‖
  by_cases hz : w = 0
  · rw [hz,norm_zero]
    positivity
  let v : H := (‖w‖:ℂ)⁻¹ • w
  have hn := (norm_pos_iff.mpr hz).ne'
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ hn]
  have he : ‖⟪v,w⟫‖ = ‖w‖ := by
    unfold v
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_conj,norm_inv,
      norm_pow,Complex.norm_real,norm_norm,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq,
      inv_mul_cancel_left₀ hn]
  rw [←he,generalOrbitArrayVector_pair_dot π g hπ hg s r a b hr.le ψ χ A hA.continuous J hψ hχ]
  simpa only [hv,mul_one] using h' r hr hrr s ψ χ hψ hχ a b v u

theorem localUnitary_original
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hbound : LocalUnitaryMaskBound π g) (hbound' : LocalUnitaryMaskBound π (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := localUnitary_norm π g hπ hg hbound hbound'
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨M,hM,h'⟩ := h J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b u
  let f := fun p : ℝ × ℝ => A p • π (g p) u
  have hf : Continuous f := hA.continuous.smul ((hπ u).comp hg)
  obtain ⟨hi,he⟩ := paperArrayOriginalNormalization_dot f hf s r a b (paperDyadicBudgetDot J)
    hr ψ χ (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)
  refine ⟨hi,?_⟩
  change ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • f p‖ ≤ _
  rw [←he]
  exact h' r hr hrr s ψ χ hψ hχ a b u

#print axioms localUnitary_weighted_pair
#print axioms localUnitary_half_pair
#print axioms localUnitary_pair
#print axioms localUnitary_norm
#print axioms localUnitary_original
end Wigner.SupplementPV
