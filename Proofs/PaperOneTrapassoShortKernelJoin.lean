module
public import PaperOneTrapassoActualMidpointGauge
public import PaperOneTrapassoFixedHilbertL2Extension

@[expose] public section

/-!
# Literal finite near-kernel decomposition into error and fixed cuts

For a pair of points whose output and midpoint belong to the
finite disjoint stopping partition, the physical gauged near
kernel is exactly the previously bounded finite short error plus
the fixed Hilbert kernels on the actual output cell and doubled
input cell. The extra doubled-input restriction is redundant on
the actual fixed band by the native short support lemma. A
weighted identity holds everywhere for tests supported on a
compact interval covered by the partition, including outside
that interval.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

def finiteShortGaugedKernelDot {ι : Type*} (S : Finset ι) (a b : ι→ℝ)
    (ε : ℝ) (δ : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℂ :=
  ∑ j∈S,if (z.1+z.2)/2∈Ico (a j) (b j) then
    (if ε < |z.1-z.2| ∧ |z.1-z.2|<b j-a j then
      shortGaugedValueDot (δ z) (z.1-z.2) else 0) else 0

def fixedShortMainKernelDot (a b ε : ℝ) (z : ℝ×ℝ) : ℂ :=
  if z.1∈Ico a b ∧ z.2∈cellDoubleDot a b then
    fixedHilbertKernelDot ε ((b-a)/32) (z.1-z.2) else 0

/-- The actual doubled input localization is automatic on the
fixed cutoff, provided the actual output is in its cell. -/
theorem fixedShortMainKernel_output_band_dot {a b ε : ℝ} (hab : a<b) (z : ℝ×ℝ) :
    fixedShortMainKernelDot a b ε z=
    if z.1∈Ico a b then
      (if ε < |z.1-z.2| ∧ |z.1-z.2|<(b-a)/32 then
        shortPlainValueDot (z.1-z.2) else 0) else 0 := by
  unfold fixedShortMainKernelDot
  by_cases hx : z.1∈Ico a b
  · rw [ite_eq_left hx]
    by_cases ht : ε < |z.1-z.2| ∧ |z.1-z.2|<(b-a)/32
    · have hy := (short_output_double_support_dot hx hab ht.2).2
      rw [ite_eq_left ht,ite_eq_left ⟨hx,hy⟩]
      unfold fixedHilbertKernelDot fixedHilbertSupportDot shortPlainValueDot
      rw [Set.indicator_of_mem ht]
    · rw [ite_eq_right ht]
      have h0 : fixedHilbertKernelDot ε ((b-a)/32) (z.1-z.2)=0 :=
        Set.indicator_of_notMem ht _
      rw [h0]
      split_ifs <;> rfl
  · rw [ite_eq_right hx,ite_eq_right (fun h=>hx h.1)]

/-- Exact pointwise identity on the original covered output and
midpoint; no additional relation between their selected cells is
assumed. -/
theorem finiteShortGaugedKernel_decompose_dot {ι : Type*} (S : Finset ι) (a b : ι→ℝ)
    (ε : ℝ) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈S,a i<b i)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (b i)))
    (z : ℝ×ℝ) (hx : ∃ i∈S,z.1∈Ico (a i) (b i))
    (hm : ∃ j∈S,(z.1+z.2)/2∈Ico (a j) (b j)) :
    finiteShortGaugedKernelDot S a b ε δ z=
      (∑ j∈S,shortCellErrorValueDot S a b j ε δ z)+
        ∑ i∈S,fixedShortMainKernelDot (a i) (b i) ε z := by
  classical
  obtain ⟨i,hi,hxi⟩ := hx
  obtain ⟨j,hj,hmj⟩ := hm
  let N : ℂ := if ε < |z.1-z.2| ∧ |z.1-z.2|<b j-a j then
    shortGaugedValueDot (δ z) (z.1-z.2) else 0
  let H : ℂ := if ε < |z.1-z.2| ∧ |z.1-z.2|<(b i-a i)/32 then
    shortPlainValueDot (z.1-z.2) else 0
  have hxOther (k : ι) (hk : k∈S) (hne : k≠i) : z.1∉Ico (a k) (b k) :=
    fun hkx=>Set.disjoint_left.mp (hD hk hi hne) hkx hxi
  have hmOther (k : ι) (hk : k∈S) (hne : k≠j) : (z.1+z.2)/2∉Ico (a k) (b k) :=
    fun hkm=>Set.disjoint_left.mp (hD hk hj hne) hkm hmj
  have hNear : finiteShortGaugedKernelDot S a b ε δ z=N := by
    unfold finiteShortGaugedKernelDot
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [ite_eq_left hmj]
    · intro k hk hne
      rw [ite_eq_right (hmOther k hk hne)]
  have hError : (∑ k∈S,shortCellErrorValueDot S a b k ε δ z)=N-H := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · unfold shortCellErrorValueDot
      rw [ite_eq_left hmj,Finset.sum_eq_single_of_mem i hi]
      · rw [ite_eq_left hxi]
      · intro k hk hne
        rw [ite_eq_right (hxOther k hk hne)]
    · intro k hk hne
      unfold shortCellErrorValueDot
      rw [ite_eq_right (hmOther k hk hne)]
  have hMain : (∑ k∈S,fixedShortMainKernelDot (a k) (b k) ε z)=H := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [fixedShortMainKernel_output_band_dot (hpos i hi),ite_eq_left hxi]
    · intro k hk hne
      rw [fixedShortMainKernel_output_band_dot (hpos k hk),ite_eq_right (hxOther k hk hne)]
  rw [hNear,hError,hMain]
  ring

/-- Pointwise equality with the main Hilbert integrand of the
actual localized test functions. -/
theorem fixedShortMainKernel_weighted_dot (a b ε : ℝ) (u v : ℝ→ℂ) (z : ℝ×ℝ) :
    conj (v z.1)*fixedShortMainKernelDot a b ε z*u z.2=
      conj ((Ico a b).indicator v z.1)*
        fixedHilbertKernelDot ε ((b-a)/32) (z.1-z.2)*
        ((cellDoubleDot a b).indicator u z.2) := by
  unfold fixedShortMainKernelDot
  by_cases hx : z.1∈Ico a b
  · by_cases hy : z.2∈cellDoubleDot a b
    · rw [ite_eq_left ⟨hx,hy⟩,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    · rw [ite_eq_right (fun h=>hy h.2),Set.indicator_of_mem hx,
        Set.indicator_of_notMem hy,mul_zero,zero_mul,mul_zero]
  · rw [ite_eq_right (fun h=>hx h.1),Set.indicator_of_notMem hx,map_zero,
      mul_zero,zero_mul,zero_mul,zero_mul]

/-- On the whole product space, the weighted near integrand is the
sum of literal error and fixed localized Hilbert integrands. Compact
support guarantees both the output and midpoint are covered;
all weighted terms vanish when either test is outside. -/
theorem finiteShortGauged_weighted_decompose_dot {ι : Type*} (S : Finset ι)
    (a b : ι→ℝ) (ε : ℝ) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈S,a i<b i)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (b i)))
    {A B : ℝ} (hCover : Icc A B⊆⋃ i∈S,Ico (a i) (b i))
    (u v : ℝ→ℂ) (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0)
    (z : ℝ×ℝ) :
    conj (v z.1)*finiteShortGaugedKernelDot S a b ε δ z*u z.2=
      (∑ j∈S,conj (v z.1)*shortCellErrorValueDot S a b j ε δ z*u z.2)+
      ∑ i∈S,conj ((Ico (a i) (b i)).indicator v z.1)*
        fixedHilbertKernelDot ε ((b i-a i)/32) (z.1-z.2)*
        ((cellDoubleDot (a i) (b i)).indicator u z.2) := by
  simp_rw [← fixedShortMainKernel_weighted_dot (u:=u) (v:=v)]
  by_cases hx : z.1∈Icc A B
  · by_cases hy : z.2∈Icc A B
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hCover hx)
      obtain ⟨hiS,hxi⟩ := Set.mem_iUnion.mp hi
      have hm : (z.1+z.2)/2∈Icc A B :=
        ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hCover hm)
      obtain ⟨hjS,hmj⟩ := Set.mem_iUnion.mp hj
      rw [finiteShortGaugedKernel_decompose_dot S a b ε δ hpos hD z ⟨i,hiS,hxi⟩ ⟨j,hjS,hmj⟩]
      simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    · simp [huS z.2 hy]
  · simp [hvS z.1 hx]

#print axioms fixedShortMainKernel_output_band_dot
#print axioms finiteShortGaugedKernel_decompose_dot
#print axioms fixedShortMainKernel_weighted_dot
#print axioms finiteShortGauged_weighted_decompose_dot
end Wigner.PaperOneTrapasso
