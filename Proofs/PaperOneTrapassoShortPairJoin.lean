module
public import PaperOneTrapassoShortKernelJoin

@[expose] public section

/-!
# Actual integral join of the finite short main and error

The physical gauged near integrand splits into literal finite
short error terms and localized fixed-cut Hilbert terms. Each is
actually integrable (the former by the finite rectangle Schur
bound, the latter by the actual integrable convolution and L²
representative). Thus finite integral additivity is legitimate;
the sharp localized fixed bound and actual error bound give an
absolute near constant.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate

def shortFiniteConstantDot : ℝ := 600*48+(6/Real.pi)*Real.sqrt 48

theorem shortFiniteConstant_nonneg_dot : 0≤shortFiniteConstantDot := by
  unfold shortFiniteConstantDot
  positivity

theorem finiteShortGauged_pair_decompose_dot {ι : Type*} (S : Finset ι)
    (a b : ι→ℝ) {ε : ℝ} (hε : 0<ε) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈S,a i<b i)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (b i)))
    (hRatio : ∀ i∈S,∀ j∈S,∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i≤16*(b j-a j))
    (hδ : ∀ j∈S,∀ z : ℝ×ℝ,(z.1+z.2)/2∈Ico (a j) (b j) →
      |z.1-z.2|<b j-a j → |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2))
    (hδM : Measurable δ)
    {A B : ℝ} (hCover : Icc A B⊆⋃ i∈S,Ico (a i) (b i))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*finiteShortGaugedKernelDot S a b ε δ z*u z.2)
      ((volume : Measure ℝ).prod volume) ∧
    schurPairDot volume volume (finiteShortGaugedKernelDot S a b ε δ) u v=
      (∑ j∈S,schurPairDot volume volume (shortCellErrorValueDot S a b j ε δ) u v)+
      ∑ i∈S,fixedHilbertPairDot ε ((b i-a i)/32)
        ((cellDoubleDot (a i) (b i)).indicator u) ((Ico (a i) (b i)).indicator v) := by
  let E : ι→ℝ×ℝ→ℂ := fun j z=>conj (v z.1)*shortCellErrorValueDot S a b j ε δ z*u z.2
  let U : ι→ℝ→ℂ := fun i=>(cellDoubleDot (a i) (b i)).indicator u
  let V : ι→ℝ→ℂ := fun i=>(Ico (a i) (b i)).indicator v
  let M : ι→ℝ×ℝ→ℂ := fun i z=>conj (V i z.1)*
    fixedHilbertKernelDot ε ((b i-a i)/32) (z.1-z.2)*U i z.2
  let F : ℝ×ℝ→ℂ := fun z=>conj (v z.1)*finiteShortGaugedKernelDot S a b ε δ z*u z.2
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have huI := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hEI (j : ι) (hj : j∈S) : Integrable (E j) μ :=
    (actual_short_error_block_bound_dot (hpos j hj) _ u v
      (shortCellErrorValue_measurable_dot S a b j ε δ hδM) huM hvM huI hvI
      (shortCellErrorValue_cap_dot S a b hj hε δ hpos hD hRatio (hδ j hj))).1
  have hUM (i : ι) : Measurable (U i) := huM.indicator measurableSet_Icc
  have hVM (i : ι) : Measurable (V i) := hvM.indicator measurableSet_Ico
  have hUL (i : ι) : MemLp (U i) 2 volume := hu.indicator measurableSet_Icc.nullMeasurableSet
  have hVL (i : ι) : MemLp (V i) 2 volume := hv.indicator measurableSet_Ico.nullMeasurableSet
  have hMI (i : ι) (_hi : i∈S) : Integrable (M i) μ :=
    (convolution_schur_bound_dot (fixedHilbertKernelDot ε ((b i-a i)/32)) (U i) (V i)
      (fixedHilbertKernel_measurable_dot _ _) (fixedHilbertKernel_integrable_dot hε)
      (hUM i) (hVM i) (hUL i) (hVL i)).1
  have hEq (z : ℝ×ℝ) : F z=(∑ j∈S,E j z)+(∑ i∈S,M i z) :=
    finiteShortGauged_weighted_decompose_dot S a b ε δ hpos hD hCover u v huS hvS z
  have hSumE := integrable_finsetSum S hEI
  have hSumM := integrable_finsetSum S hMI
  have hFI : Integrable F μ := (hSumE.add hSumM).congr
    (Filter.Eventually.of_forall fun z=>(hEq z).symm)
  refine ⟨hFI,?_⟩
  change (∫ z,F z ∂μ)=
    (∑ j∈S,∫ z,E j z ∂μ)+∑ i∈S,fixedHilbertPairDot ε ((b i-a i)/32) (U i) (V i)
  calc
    _ = ∫ z,(∑ j∈S,E j z)+(∑ i∈S,M i z) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hEq)
    _ = (∫ z,∑ j∈S,E j z ∂μ)+(∫ z,∑ i∈S,M i z ∂μ) :=
      integral_add hSumE hSumM
    _ = (∑ j∈S,∫ z,E j z ∂μ)+(∑ i∈S,∫ z,M i z ∂μ) := by
      rw [integral_finsetSum S hEI,integral_finsetSum S hMI]
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun i _=>?_ 
      exact (fixedHilbertPair_as_schur_dot hε (U i) (V i) (hUM i) (hVM i) (hUL i) (hVL i)).symm

/-- Actual finite near pair bound in terms of the two true L²
energies and a numerical absolute constant. -/
theorem finiteShortGauged_pair_bound_dot {ι : Type*} (S : Finset ι)
    (a b : ι→ℝ) {ε : ℝ} (hε : 0<ε) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈S,a i<b i)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (b i)))
    (hRatio : ∀ i∈S,∀ j∈S,∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i≤16*(b j-a j))
    (hδ : ∀ j∈S,∀ z : ℝ×ℝ,(z.1+z.2)/2∈Ico (a j) (b j) →
      |z.1-z.2|<b j-a j → |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2))
    (hδM : Measurable δ)
    {A B : ℝ} (hCover : Icc A B⊆⋃ i∈S,Ico (a i) (b i))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*finiteShortGaugedKernelDot S a b ε δ z*u z.2)
      ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (finiteShortGaugedKernelDot S a b ε δ) u v‖≤
      shortFiniteConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  have h := finiteShortGauged_pair_decompose_dot S a b hε δ hpos hD hRatio hδ hδM hCover u v huM hvM hu hv huS hvS
  have huI := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hvI := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hErr := short_finite_error_pair_bound_dot S a b hε δ
    hpos hD hRatio hδ hδM u v huM hvM huI hvI
  have hMain := fixedHilbert_finite_short_main_dot S a b hε hpos hD hRatio u v huM hvM hu hv
  let E := ∑ j∈S,schurPairDot volume volume (shortCellErrorValueDot S a b j ε δ) u v
  let M := ∑ i∈S,fixedHilbertPairDot ε ((b i-a i)/32)
        ((cellDoubleDot (a i) (b i)).indicator u) ((Ico (a i) (b i)).indicator v)
  let U := ∫ y,‖u y‖^2
  let V := ∫ x,‖v x‖^2
  refine ⟨h.1,?_⟩
  rw [h.2]
  change ‖E+M‖≤shortFiniteConstantDot*(Real.sqrt V*Real.sqrt U)
  have hE : ‖E‖≤600*(Real.sqrt (48*V)*Real.sqrt (48*U)) := hErr
  have hM : ‖M‖≤(6/Real.pi)*(Real.sqrt (1*V)*Real.sqrt (48*U)) := hMain
  calc
    _ ≤ ‖E‖+‖M‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hE hM
    _ = shortFiniteConstantDot*(Real.sqrt V*Real.sqrt U) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤48),Real.sqrt_mul (by norm_num : (0:ℝ)≤48),one_mul]
      unfold shortFiniteConstantDot
      calc
        _ = (600*(Real.sqrt 48)^2+(6/Real.pi)*Real.sqrt 48)*(Real.sqrt V*Real.sqrt U) := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤48)]

#print axioms shortFiniteConstant_nonneg_dot
#print axioms finiteShortGauged_pair_decompose_dot
#print axioms finiteShortGauged_pair_bound_dot
end Wigner.PaperOneTrapasso
