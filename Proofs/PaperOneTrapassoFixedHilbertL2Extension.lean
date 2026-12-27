module
public import PaperOneTrapassoConvolutionL2Extension
public import PaperOneTrapassoFixedHilbert
public import PaperOneTrapassoOverlap

@[expose] public section

/-!
# Actual fixed-cut Hilbert L² and localized main term

The sharp 6/π bound on Schwartz tests is imported from the literal
fixed-cut Fourier proof. The generic convolution extension uses
only the integrability of the same fixed-cut kernel to establish
continuity of the physical pairing. Cutoffs may depend on the
output cell *only after* the bound has been extended, on a disjoint
finite output localization. No variable-cutoff theorem is assumed.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped SchwartzMap ComplexConjugate BigOperators
attribute [local instance] Classical.propDecidable

theorem fixedHilbertKernel_measurable_dot (ε H : ℝ) :
    Measurable (fixedHilbertKernelDot ε H) := by
  unfold fixedHilbertKernelDot
  apply Measurable.indicator _ (fixedHilbertSupport_measurable_dot ε H)
  fun_prop

/-- The actual convolution-integral test pairing equals the literal
x,y product-space kernel pairing. Fubini is now justified on actual
measurable L² tests by the fixed-cut Schur lemma, not by an extra
integrability hypothesis. -/
theorem fixedHilbertPair_as_schur_dot {ε H : ℝ} (hε : 0<ε) (u v : ℝ→ℂ)
    (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    fixedHilbertPairDot ε H u v =
      convolutionSchurPairDot (fixedHilbertKernelDot ε H) u v := by
  let k := fixedHilbertKernelDot ε H
  let F : ℝ×ℝ→ℂ := fun z => conj (v z.1)*k (z.1-z.2)*u z.2
  have hI : Integrable F ((volume : Measure ℝ).prod volume) :=
    (convolution_schur_bound_dot k u v (fixedHilbertKernel_measurable_dot ε H)
      (fixedHilbertKernel_integrable_dot hε) huM hvM hu hv).1
  rw [fixedHilbertPair_literal_dot,convolutionSchurPairDot,schurPairDot]
  change (∫ x,conj (v x)*(∫ t,k t*u (x-t)))=∫ z,F z ∂(volume : Measure ℝ).prod volume
  rw [integral_prod F hI]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  have he := (volume.measurePreserving_sub_left x).integral_comp
    (measurableEmbedding_subLeft x) (fun t : ℝ => conj (v x)*(k t*u (x-t)))
  simpa only [F,sub_sub_cancel,mul_assoc] using he.symm

/-- Literal uniform fixed truncation estimate on arbitrary measurable
L² representatives, with no L¹ test restriction. -/
theorem fixedHilbertPair_actual_L2_bound_dot {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖fixedHilbertPairDot ε H u v‖≤
      (6/Real.pi)*(‖hv.toLp v‖*‖hu.toLp u‖) := by
  let k := fixedHilbertKernelDot ε H
  have hSharp (U V : 𝓢(ℝ,ℂ)) :
      ‖convolutionSchurPairDot k U V‖≤
        (6/Real.pi)*(‖V.toLp 2 (volume : Measure ℝ)‖*‖U.toLp 2 (volume : Measure ℝ)‖) := by
    rw [← fixedHilbertPair_as_schur_dot hε U V U.continuous.measurable V.continuous.measurable
      (U.memLp 2 two_ne_zero volume) (V.memLp 2 two_ne_zero volume)]
    exact fixedHilbertPair_schwartz_bound_dot hε hEH U V
  rw [fixedHilbertPair_as_schur_dot hε u v huM hvM hu hv]
  exact convolution_schur_sharp_extension_dot k (fixedHilbertKernel_measurable_dot ε H)
    (fixedHilbertKernel_integrable_dot hε) (6/Real.pi) hSharp u v huM hvM hu hv

/-- Include the possibly empty band ε ≥ H, needed for finite cells
whose small fixed upper cut is below the global lower truncation. -/
theorem fixedHilbertPair_actual_L2_bound_all_upper_dot {ε : ℝ} (hε : 0<ε) (H : ℝ)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖fixedHilbertPairDot ε H u v‖≤
      (6/Real.pi)*(‖hv.toLp v‖*‖hu.toLp u‖) := by
  by_cases hEH : ε≤H
  · exact fixedHilbertPair_actual_L2_bound_dot hε hEH u v huM hvM hu hv
  · have hs : fixedHilbertSupportDot ε H=∅ := by
      ext t
      simp only [fixedHilbertSupportDot,mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun ht => hEH (ht.1.le.trans ht.2.le)
    have hk : fixedHilbertKernelDot ε H=0 := by
      unfold fixedHilbertKernelDot
      rw [hs,Set.indicator_empty']
    rw [fixedHilbertPair_literal_dot,hk]
    simp only [Pi.zero_apply,zero_mul,integral_zero,mul_zero,norm_zero]
    positivity

/-- Only the actual energy in the corresponding localized test set
enters the sharp fixed-cut pairing bound. -/
theorem fixedHilbertPair_localized_L2_dot {ε : ℝ} (hε : 0<ε) (H : ℝ)
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖fixedHilbertPairDot ε H (A.indicator u) (B.indicator v)‖ ≤
      (6/Real.pi)*(Real.sqrt (∫ x in B,‖v x‖^2)*
        Real.sqrt (∫ y in A,‖u y‖^2)) := by
  let huA := hu.indicator hA.nullMeasurableSet
  let hvB := hv.indicator hB.nullMeasurableSet
  have h := fixedHilbertPair_actual_L2_bound_all_upper_dot hε H
    (A.indicator u) (B.indicator v) (huM.indicator hA) (hvM.indicator hB) huA hvB
  have huEq : (fun y => ‖A.indicator u y‖^2) = A.indicator (fun y => ‖u y‖^2) := by
    funext y
    by_cases hy : y∈A
    · simp only [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  have hvEq : (fun x => ‖B.indicator v x‖^2) = B.indicator (fun x => ‖v x‖^2) := by
    funext x
    by_cases hx : x∈B
    · simp only [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  rw [← l2_energy_toLp_dot huA,← l2_energy_toLp_dot hvB,huEq,hvEq,
    integral_indicator hA,integral_indicator hB] at h
  exact h

/-- The actual small-band main term, a sum of fixed cuts localized
to the disjoint output cells and their doubled input cells. The
variable upper radii s_i/32 never enter one unlocalized operator. -/
theorem fixedHilbert_finite_short_main_dot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    {ε : ℝ} (hε : 0<ε)
    (hpos : ∀ i∈s,a i<b i)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)))
    (hRatio : ∀ i∈s, ∀ j∈s, ∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i≤16*(b j-a j))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖∑ i∈s,fixedHilbertPairDot ε ((b i-a i)/32)
      ((cellDoubleDot (a i) (b i)).indicator u) ((Ico (a i) (b i)).indicator v)‖ ≤
      (6/Real.pi)*(Real.sqrt ((1:ℝ)*(∫ x,‖v x‖^2))*
        Real.sqrt ((48:ℝ)*(∫ y,‖u y‖^2))) := by
  let A : ι→Set ℝ := fun i => Ico (a i) (b i)
  let B : ι→Set ℝ := fun i => cellDoubleDot (a i) (b i)
  have hA (i : ι) (_hi : i∈s) : MeasurableSet (A i) := measurableSet_Ico
  have hB (i : ι) (_hi : i∈s) : MeasurableSet (B i) := measurableSet_Icc
  have hOB (y : ℝ) : (s.filter (fun i => y∈B i)).card≤48 :=
    finite_cell_doubles_overlap_dot s a b hpos hdis hRatio y
  let Z : ι→ℂ := fun i => fixedHilbertPairDot ε ((b i-a i)/32)
    ((B i).indicator u) ((A i).indicator v)
  have hLocal (i : ι) (hi : i∈s) :
      ‖Z i‖≤(6/Real.pi)*(Real.sqrt (∫ x in A i,‖v x‖^2)*
        Real.sqrt (∫ y in B i,‖u y‖^2)) :=
    fixedHilbertPair_localized_L2_dot hε _ (B i) (A i) (hB i hi) (hA i hi) u v huM hvM hu hv
  simpa [Z,A,B] using finite_localized_pairing_sum_dot volume s A B 1 48 hA hB (finite_disjoint_overlap_one_dot s A hdis) hOB
    (fun x => ‖v x‖^2) (fun y => ‖u y‖^2)
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) _ (by positivity) Z hLocal

#print axioms fixedHilbertKernel_measurable_dot
#print axioms fixedHilbertPair_as_schur_dot
#print axioms fixedHilbertPair_actual_L2_bound_dot
#print axioms fixedHilbertPair_actual_L2_bound_all_upper_dot
#print axioms fixedHilbertPair_localized_L2_dot
#print axioms fixedHilbert_finite_short_main_dot
end Wigner.PaperOneTrapasso
