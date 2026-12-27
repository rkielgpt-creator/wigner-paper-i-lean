module
public import WignerSupplementGeneralWeightedAmplitudeDot

@[expose] public section

/-! Partition a completely arbitrary finite absolute-index mask
into its two orders, retaining every pair's separate two profiles.
The diagonal belongs to the first order, the reverse order is
strict. Smooth amplitude and the two character frequencies are
swapped together with the physical coordinates. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Flandrin.InverseCutoff MeasureTheory Set Matrix
open scoped ComplexInnerProductSpace Matrix.Norms.Operator ContDiff BigOperators

theorem paperAbsolute_gap_dot (p : MaskIndex) (hp : p.1 ≤ p.2) :
    absoluteOrderIndexDot (gapIndex p) = p := by
  unfold absoluteOrderIndexDot gapIndex
  exact Prod.ext rfl (by omega)

theorem paperAbsoluteOrdered_gapImage_dot (s : Finset MaskIndex)
    (hs : ∀ p ∈ s, p.1 ≤ p.2) :
    absoluteOrderedMaskDot (s.image gapIndex) = s := by
  classical
  ext p
  constructor
  · intro hmem
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rwa [paperAbsolute_gap_dot p (hs p hp)]
  · intro hp
    exact Finset.mem_image.mpr ⟨gapIndex p,
      Finset.mem_image.mpr ⟨p,hp,rfl⟩,paperAbsolute_gap_dot p (hs p hp)⟩

theorem paperArrayCoefficient_ordered_reindex_dot (s : Finset MaskIndex)
    (hs : ∀ p ∈ s, p.1 ≤ p.2) (r a b : ℝ) (ψ χ : MaskIndex → ℝ → ℂ)
    (f : ℝ × ℝ → ℂ) :
    paperArrayCoefficientDot (absoluteOrderedMaskDot (s.image gapIndex)) r a b
      ((ψ ∘ absoluteOrderIndexDot) ∘ gapIndex)
      ((χ ∘ absoluteOrderIndexDot) ∘ gapIndex) f =
    paperArrayCoefficientDot s r a b ψ χ f := by
  rw [paperAbsoluteOrdered_gapImage_dot s hs]
  unfold paperArrayCoefficientDot
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Function.comp_apply,paperAbsolute_gap_dot p (hs p hp)]

theorem paperArrayCoefficient_swap_dot (s : Finset MaskIndex) (r a b : ℝ)
    (ψ χ : MaskIndex → ℝ → ℂ) (f : ℝ × ℝ → ℂ) :
    paperArrayCoefficientDot s r a b ψ χ f =
      paperArrayCoefficientDot (s.image Prod.swap) r b a
        (χ ∘ Prod.swap) (ψ ∘ Prod.swap) (f ∘ Prod.swap) := by
  let : SFinite separatedBumpMeasureDot := by unfold separatedBumpMeasureDot; infer_instance
  unfold paperArrayCoefficientDot
  rw [Finset.sum_image Prod.swap_injective.injOn]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Function.comp_apply,Prod.swap_prod_mk,
    separatedScaledBoxDot,separatedWeightedBoxDot]
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Prod.snd_swap,Prod.fst_swap]
  rw [mul_comm (paperModulatedBumpDot (ψ (i,j)) a (scale r i) p.2)
    (paperModulatedBumpDot (χ (i,j)) b (scale r j) p.1)]

theorem paperLocalPhysical_swap_dot {d : ℕ} (P Q : Mat d) (p : ℝ × ℝ) :
    localPhysical P Q p = localPhysical Q P p.swap := by
  unfold localPhysical physicalPair mix
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [add_comm]

theorem general_half_physical_weighted_bound_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hscalar : GeneralSpScalarInputDot P Q) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, p.1 ≤ p.2) →
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ (a b : ℝ) (v u : PhysicalH d),
        ‖paperArrayCoefficientDot s r a b ψ χ
          (fun p => A p * ⟪v,localPhysical P Q p u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := general_ordered_physical_weighted_bound_dot hd hp hq hscalar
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

/-- Supplement Lemma 5.2 for arbitrary positive definite forms,
arbitrary finite pairs, pair-dependent doubly cancelling smooth
profiles, independent real character frequencies and an arbitrary
fixed smooth amplitude. This statement is explicitly conditional
on the general scalar input of Lemma 5.1, in both coordinate orders. -/
theorem general_physical_weighted_pair_bound_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hpq : GeneralSpScalarInputDot P Q) (hqp : GeneralSpScalarInputDot Q P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ (a b : ℝ) (v u : PhysicalH d),
        ‖paperArrayCoefficientDot s r a b ψ χ
          (fun p => A p * ⟪v,localPhysical P Q p u⟫)‖ ≤ M*‖v‖*‖u‖ := by
  obtain ⟨r₁,hr₁,h₁⟩ := general_half_physical_weighted_bound_dot hd hp hq hpq
  obtain ⟨r₂,hr₂,h₂⟩ := general_half_physical_weighted_bound_dot hd hq hp hqp
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro J A hA
  obtain ⟨M,hM,h⟩ := h₁ J A hA
  have hSwap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => A p.swap) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨N,hN,g⟩ := h₂ J (fun p => A p.swap) hSwap
  refine ⟨M+N,add_nonneg hM hN,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v u
  let q := fun p : MaskIndex => p.1 ≤ p.2
  let s₁ := s.filter q
  let s₂ := s.filter fun p => ¬q p
  let f := fun p : ℝ × ℝ => A p * ⟪v,localPhysical P Q p u⟫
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
  have h2 := g r hr (hrr.trans (min_le_right _ _)) (s₂.image Prod.swap)
    (χ ∘ Prod.swap) (ψ ∘ Prod.swap) hs₂ hψ₂ hχ₂ b a v u
  have hf : f ∘ Prod.swap = fun p => A p.swap * ⟪v,localPhysical Q P p u⟫ := by
    funext p
    dsimp [f]
    rw [paperLocalPhysical_swap_dot P Q p.swap,Prod.swap_swap]
  change ‖paperArrayCoefficientDot s r a b ψ χ f‖ ≤ _
  rw [he,paperArrayCoefficient_swap_dot s₂ r a b ψ χ f,hf]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

#print axioms paperAbsoluteOrdered_gapImage_dot
#print axioms paperArrayCoefficient_ordered_reindex_dot
#print axioms paperArrayCoefficient_swap_dot
#print axioms paperLocalPhysical_swap_dot
#print axioms general_half_physical_weighted_bound_dot
#print axioms general_physical_weighted_pair_bound_dot
end Flandrin.Graph
