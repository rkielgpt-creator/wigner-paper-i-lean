module
public import LocalMaskMeasure

@[expose] public section

/-! Local scalar translation estimates on the chart give the comparison
bound on the physical Hilbert space with exactly one Haar-volume factor. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set
open scoped ENNReal

variable {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} {P r : ℝ} {ψ χ : MaskIndex → ℝ → ℂ} {s : Finset MaskIndex}

def comparisonFamily (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)
    (g : ℝ × ℝ → G) : LocalFamily d := fun x y => π (g (x,y))

theorem mask_integral (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)
    {g : ℝ × ℝ → G} (hg : Measurable g) (hπ : ∀ v, Continuous (fun h => π h v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P) (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b r : ℝ) (v : PhysicalH d) :
    representationIntegralDot (maskMeasure s) π (maskMap s g r) (maskKernel s ψ χ a b r) v =
      ∑ p ∈ s, bandPiece (comparisonFamily π g) v ψ χ a b r p := by
  have hi := orbit_integrable π hπ (maskMap_measurable s hg r)
    (maskKernel_integrable hψ hχ a b r) v
  unfold representationIntegralDot maskMeasure
  erw [integral_prod _ hi,integral_count,← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro p _
  have hg' : Measurable (g ∘ maskArgs r p) :=
    hg.comp (by unfold maskArgs; fun_prop)
  have hp := orbit_integrable π hπ hg'
    (maskWeight_integrable (hψ p p.2) (hχ p p.2) a b r) v
  erw [integral_prod_symm _ hp]
  unfold bandPiece scaledPiece productPiece axisPiece
  apply integral_congr_ae
  filter_upwards with y
  erw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [maskKernel,maskWeight,maskMap,maskArgs,Function.comp_apply,comparisonFamily]
  rw [mul_smul]

variable [Mul G]

def ScalarMaskEstimate (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r C : ℝ) : Prop :=
  ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
    localL2MassDot (μ.restrict T) f ≠ ∞ →
    localL2MassDot (μ.restrict S) (localScalarTranslationDot (maskMeasure s)
      (maskMap s g r) (maskKernel s ψ χ a b r) f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f

theorem mask_transfer [Nonempty G] (μ : Measure G) (S T : Set G)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Measurable g)
    (hr : 0 < r) (htranslate : ∀ h ∈ S, ∀ z : ℝ × ℝ,
      |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ T)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P) (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (a b C : ℝ) (hC : 0 ≤ C) (hscalar : ScalarMaskEstimate μ S T g s ψ χ a b r C)
    (v : PhysicalH d) :
    ‖∑ p ∈ s, bandPiece (comparisonFamily π g) v ψ χ a b r p‖ ≤
      C * √((μ T).toReal/(μ S).toReal) * ‖v‖ := by
  rw [← mask_integral π hg hπ hψ hχ]
  refine local_orbit_transfer μ _ π _ _ S T hS hT hS₀ hSfin hTfin hmul ?_
    hπ (maskMap_measurable s hg r) (maskKernel_integrable hψ hχ a b r) C hC hscalar v
  intro h hh
  refine ae_of_all _ fun z hz => ?_
  have hsmall := maskArgs_small hr z.1 (maskWeight_support
    (hψ z.1 z.1.2) (hχ z.1 z.1.2) a b r (z := z.2) hz)
  exact htranslate h hh _ hsmall.1 hsmall.2

#print axioms mask_integral
#print axioms mask_transfer
end Flandrin.Graph
