module
public import PaperOneTrapassoFiniteKernelSum
public import PaperOneTrapassoLongPairProduct
public import PaperOneTrapassoShortKernelGeometry

@[expose] public section

/-!
# Actual positive long-cell operators, their scale sums and T T*

This module represents the original physical positive-separation
kernel on each bounded midpoint cell, not an abstract bounded
operator with a postulated kernel. Its exact output and input
windows follow from midpoint/separation. At a fixed separation
scale the cells are disjoint in midpoint, so the actual finite
operator sum has uniformly bounded row/column integrals. The
product integral of Lemma 4.7 is exactly the scalar kernel of the
actual operator composition with adjoint.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory ContinuousLinearMap
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- Nonzero values lie in both original half-open windows and the
true positive truncation. -/
theorem positiveLongCell_nonzero_filter_dot (γ : ℝ→ℝ) (a b R ε x y : ℝ)
    (hn : positiveLongCellKernelDot γ a b R ε x y≠0) :
    (x+y)/2∈Ico a b ∧ x-y∈Ico R (2*R) ∧ ε<x-y := by
  by_contra h
  exact hn (if_neg h)

/-- Exact output/input windows for every nonzero kernel value. -/
theorem positiveLongCell_support_dot (γ : ℝ→ℝ) (a b R ε x y : ℝ)
    (hn : positiveLongCellKernelDot γ a b R ε x y≠0) :
    x∈Icc (a+R/2) (b+R) ∧ y∈Icc (a-R) (b-R/2) := by
  have h := positiveLongCell_nonzero_filter_dot γ a b R ε x y hn
  exact ⟨⟨by linarith [h.1.1,h.2.1.1],by linarith [h.1.2,h.2.1.2]⟩,
    ⟨by linarith [h.1.1,h.2.1.2],by linarith [h.1.2,h.2.1.1]⟩⟩

theorem positiveLongCell_measurable_dot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a b R ε : ℝ) :
    Measurable (fun z : ℝ×ℝ => positiveLongCellKernelDot γ a b R ε z.1 z.2) := by
  have hm : Measurable (fun z : ℝ×ℝ => (z.1+z.2)/2) := by fun_prop
  have ht : Measurable (fun z : ℝ×ℝ => z.1-z.2) := by fun_prop
  have hg : Measurable (fun z : ℝ×ℝ => γ ((z.1+z.2)/2)) := hγ.measurable.comp hm
  have hSet : MeasurableSet {z : ℝ×ℝ | (z.1+z.2)/2∈Ico a b ∧
      z.1-z.2∈Ico R (2*R) ∧ ε<z.1-z.2} :=
    (measurableSet_Ico.preimage hm).inter
      ((measurableSet_Ico.preimage ht).inter (measurableSet_lt measurable_const ht))
  unfold positiveLongCellKernelDot
  exact Measurable.ite hSet (by fun_prop) measurable_const

theorem positiveLongCell_cap_dot (γ : ℝ→ℝ) (a b R ε x y : ℝ) (hR : 0<R) :
    ‖positiveLongCellKernelDot γ a b R ε x y‖≤1/(2*Real.pi*R) := by
  unfold positiveLongCellKernelDot
  split_ifs with h
  · have ht : 0<x-y := hR.trans_le h.2.1.1
    rw [norm_div,Complex.norm_exp_ofReal_mul_I,short_denominator_norm_dot,abs_of_pos ht]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h.2.1.1 (by positivity))
  · rw [norm_zero]
    positivity

/-- Actual rectangular support and bound of the literal positive
long cell. The resulting operator is the true L² row-integral map. -/
def positiveLongCellDataDot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a b R ε : ℝ) (hR : 0<R) : FiniteRectKernelDot where
  K z := positiveLongCellKernelDot γ a b R ε z.1 z.2
  output := Icc (a+R/2) (b+R)
  input := Icc (a-R) (b-R/2)
  outputMeasurable := measurableSet_Icc
  inputMeasurable := measurableSet_Icc
  outputFinite := ne_of_lt measure_Icc_lt_top
  inputFinite := ne_of_lt measure_Icc_lt_top
  measurable := positiveLongCell_measurable_dot γ hγ a b R ε
  M := 1/(2*Real.pi*R)
  Mnonneg := by positivity
  cap z := positiveLongCell_cap_dot γ a b R ε z.1 z.2 hR
  support z hz := by
    by_contra hn
    have h := positiveLongCell_support_dot γ a b R ε z.1 z.2 hn
    exact hz.elim (fun hh => hh h.1) (fun hh => hh h.2)

def positiveLongScaleDataDot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R) :
    FiniteRectKernelDot :=
  finiteKernelSumDataDot S (fun i => positiveLongCellDataDot γ hγ (a i) (b i) R ε hR)

theorem positiveLongScale_cap_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R)
    (hDisj : ∀ i∈S,∀ j∈S,i≠j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (z : ℝ×ℝ) :
    ‖(positiveLongScaleDataDot S γ hγ a b R ε hR).K z‖≤1/(2*Real.pi*R) := by
  unfold positiveLongScaleDataDot
  apply finiteKernelSum_unique_bound_dot S _ z (by positivity)
  · intro i hi j hj hn hm
    by_contra hne
    exact Set.disjoint_left.mp (hDisj i hi j hj hne)
      (positiveLongCell_nonzero_filter_dot γ (a i) (b i) R ε z.1 z.2 hn).1
      (positiveLongCell_nonzero_filter_dot γ (a j) (b j) R ε z.1 z.2 hm).1
  · intro i _
    exact positiveLongCell_cap_dot γ (a i) (b i) R ε z.1 z.2 hR

theorem positiveLongScale_band_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R)
    (z : ℝ×ℝ) (h : z.1-z.2∉Ico R (2*R)) :
    (positiveLongScaleDataDot S γ hγ a b R ε hR).K z=0 := by
  change (∑ i∈S,positiveLongCellKernelDot γ (a i) (b i) R ε z.1 z.2)=0
  apply Finset.sum_eq_zero
  intro i _
  by_contra hn
  exact h (positiveLongCell_nonzero_filter_dot γ (a i) (b i) R ε z.1 z.2 hn).2.1

/-- Both row/column integrals of a complete finite scale sum cost
at most 1/(2π). Neither depends on the number of cells nor on R. -/
theorem positiveLongScale_rowColumn_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R)
    (hDisj : ∀ i∈S,∀ j∈S,i≠j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) :
    (∀ x,(∫ y,‖(positiveLongScaleDataDot S γ hγ a b R ε hR).K (x,y)‖)≤1/(2*Real.pi)) ∧
    (∀ y,(∫ x,‖(positiveLongScaleDataDot S γ hγ a b R ε hR).K (x,y)‖)≤1/(2*Real.pi)) := by
  have h := finiteKernel_band_rowColumn_dot (positiveLongScaleDataDot S γ hγ a b R ε hR)
    hR (show 0≤1/(2*Real.pi*R) by positivity)
    (positiveLongScale_cap_dot S γ hγ a b R ε hR hDisj)
    (positiveLongScale_band_dot S γ hγ a b R ε hR)
  have he : R*(1/(2*Real.pi*R))=1/(2*Real.pi) := by
    field_simp [ne_of_gt hR,Real.pi_ne_zero]
  simpa only [he] using h

theorem positiveLongScale_operator_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R) :
    finiteKernelOperatorDot (positiveLongScaleDataDot S γ hγ a b R ε hR)=
      ∑ i∈S,finiteKernelOperatorDot (positiveLongCellDataDot γ hγ (a i) (b i) R ε hR) :=
  finiteKernelOperator_sum_dot S _

theorem positiveLongScale_operator_norm_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a b : ι→ℝ) (R ε : ℝ) (hR : 0<R)
    (hDisj : ∀ i∈S,∀ j∈S,i≠j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) :
    ‖finiteKernelOperatorDot (positiveLongScaleDataDot S γ hγ a b R ε hR)‖≤1/(2*Real.pi) := by
  have hB : (0:ℝ)≤1/(2*Real.pi) := by positivity
  have h := positiveLongScale_rowColumn_dot S γ hγ a b R ε hR hDisj
  have hOp := finiteKernelOperator_norm_dot (positiveLongScaleDataDot S γ hγ a b R ε hR)
    hB hB h.1 h.2
  simpa only [← pow_two,Real.sq_sqrt hB] using hOp

/-- Actual composition with adjoint of the two true represented
positive cells, not just formal multiplication of kernels. -/
def positiveLongCellProductDataDot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a b c d N ε : ℝ) (hI : 0<N*(b-a)) (hJ : 0<N*(d-c)) : FiniteRectKernelDot :=
  finiteKernelCompositionDataDot
    (positiveLongCellDataDot γ hγ a b (N*(b-a)) ε hI)
    (finiteKernelAdjointDataDot (positiveLongCellDataDot γ hγ c d (N*(d-c)) ε hJ))

theorem positiveLongCellProduct_operator_dot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a b c d N ε : ℝ) (hI : 0<N*(b-a)) (hJ : 0<N*(d-c)) :
    finiteKernelOperatorDot (positiveLongCellProductDataDot γ hγ a b c d N ε hI hJ)=
      (finiteKernelOperatorDot (positiveLongCellDataDot γ hγ a b (N*(b-a)) ε hI)).comp
      (finiteKernelOperatorDot (positiveLongCellDataDot γ hγ c d (N*(d-c)) ε hJ)).adjoint := by
  rw [positiveLongCellProductDataDot,finiteKernelOperator_composition_dot,
    finiteKernelOperator_adjoint_dot]

theorem positiveLongCellProduct_value_dot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a b c d N ε x z : ℝ) (hI : 0<N*(b-a)) (hJ : 0<N*(d-c)) (hε : 0<ε) :
    (positiveLongCellProductDataDot γ hγ a b c d N ε hI hJ).K (x,z)=
      pairLongKernelDot γ a b c d N ε x z := by
  change (∫ y,positiveLongCellKernelDot γ a b (N*(b-a)) ε x y*
    conj (positiveLongCellKernelDot γ c d (N*(d-c)) ε z y))=_
  exact pairLongKernel_eq_product_integral_dot γ a b c d N ε x z hε

#print axioms positiveLongCell_nonzero_filter_dot
#print axioms positiveLongCell_support_dot
#print axioms positiveLongCell_measurable_dot
#print axioms positiveLongCell_cap_dot
#print axioms positiveLongScale_cap_dot
#print axioms positiveLongScale_band_dot
#print axioms positiveLongScale_rowColumn_dot
#print axioms positiveLongScale_operator_dot
#print axioms positiveLongScale_operator_norm_dot
#print axioms positiveLongCellProduct_operator_dot
#print axioms positiveLongCellProduct_value_dot
end Wigner.PaperOneTrapasso
