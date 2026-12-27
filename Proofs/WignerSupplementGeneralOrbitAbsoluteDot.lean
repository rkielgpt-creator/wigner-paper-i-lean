module
public import WignerSupplementGeneralOrbitWeightedDot

@[expose] public section

/-! Both coordinate orders for the general unitary representation.
The scalar inputs are required for the same surface in each order
and the weighted dyadic integral is not restricted to rectangles
or to independent coordinate-indexed profiles. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph Flandrin.InverseCutoff MeasureTheory Set
open scoped ComplexInnerProductSpace ContDiff BigOperators

variable {G H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem general_half_orbit_weighted_pair_dot
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, p.1 ≤ p.2) →
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot s r a b ψ χ
        (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := general_ordered_orbit_weighted_pair_dot μ S T hS hT hS₀ hSfin hTfin
    π g hmul hπ hg hscalar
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

theorem general_orbit_weighted_pair_dot
    (μ : Measure G) (S T S' T' : Set G)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hS' : MeasurableSet S') (hT' : MeasurableSet T')
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (hS'₀ : μ S' ≠ 0) (hS'fin : μ S' ≠ (⊤ : ENNReal)) (hT'fin : μ T' ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g)
    (hscalar' : GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v u : H),
      ‖paperArrayCoefficientDot s r a b ψ χ (fun p => A p * ⟪v,π (g p) u⟫)‖ ≤
        M*‖v‖*‖u‖ := by
  obtain ⟨r₁,hr₁,h₁⟩ := general_half_orbit_weighted_pair_dot μ S T hS hT hS₀ hSfin hTfin
    π g hmul hπ hg hscalar
  obtain ⟨r₂,hr₂,h₂⟩ := general_half_orbit_weighted_pair_dot μ S' T' hS' hT' hS'₀ hS'fin hT'fin
    π (g ∘ Prod.swap) hmul hπ (hg.comp (continuous_snd.prodMk continuous_fst)) hscalar'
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

/-- The actual dyadic operator on any Hilbert space. This is the
finite normalized product integral from the written lemma. -/
def generalOrbitArrayVectorDot (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (s : Finset MaskIndex) (r a b : ℝ) (ψ χ : MaskIndex → ℝ → ℂ)
    (A : ℝ × ℝ → ℂ) (u : H) : H :=
  ∑ p ∈ s, separatedScaledBoxDot
    (fun x y => A (x,y) • π (g (x,y)) u)
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G] in
theorem generalOrbitArrayVector_pair_dot (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (s : Finset MaskIndex) (r a b : ℝ) (hr : 0 ≤ r)
    (ψ χ : MaskIndex → ℝ → ℂ) (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (J : ℕ → ℝ) (hψ : ∀ p ∈ s, PaperDyadicBumpDot J (ψ p))
    (hχ : ∀ p ∈ s, PaperDyadicBumpDot J (χ p)) (v u : H) :
    ⟪v,generalOrbitArrayVectorDot π g s r a b ψ χ A u⟫ =
      paperArrayCoefficientDot s r a b ψ χ (fun p => A p * ⟪v,π (g p) u⟫) := by
  unfold generalOrbitArrayVectorDot paperArrayCoefficientDot
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hi := separatedScaledBox_integrable_dot (fun x y => A (x,y) • π (g (x,y)) u)
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScale_nonneg_dot hr p.1) (separatedDyadicScale_nonneg_dot hr p.2)
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.1) (by norm_num : 0 ≤ (2:ℝ)))
    (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr p.2) (by norm_num : 0 ≤ (2:ℝ)))
    (paperModulatedBump_data_dot (hψ p hp).cancellingBump a r p.1).1
    (paperModulatedBump_data_dot (hχ p hp).cancellingBump b r p.2).1
    ((hA.smul ((hπ u).comp hg)).continuousOn)
  change (innerSL ℂ v) (separatedScaledBoxDot _ _ _ _ _) = _
  rw [separatedScaledBox_clm_dot _ _ _ _ _ (innerSL ℂ v) hi]
  simp only [innerSL_apply_apply,inner_smul_right]

theorem general_orbit_weighted_norm_dot
    (μ : Measure G) (S T S' T' : Set G)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hS' : MeasurableSet S') (hT' : MeasurableSet T')
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (hS'₀ : μ S' ≠ 0) (hS'fin : μ S' ≠ (⊤ : ENNReal)) (hT'fin : μ T' ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g)
    (hscalar' : GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      ‖generalOrbitArrayVectorDot π g s r a b ψ χ A u‖ ≤ M*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := general_orbit_weighted_pair_dot μ S T S' T' hS hT hS' hT'
    hS₀ hSfin hTfin hS'₀ hS'fin hT'fin π g hmul hπ hg hscalar hscalar'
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

#print axioms general_half_orbit_weighted_pair_dot
#print axioms general_orbit_weighted_pair_dot
#print axioms generalOrbitArrayVector_pair_dot
#print axioms general_orbit_weighted_norm_dot
end Wigner.SupplementPV
