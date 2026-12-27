module
public import PaperOneTrapassoPositiveLongOperator

@[expose] public section

/-!
# Actual composition absolute integrals and literal double cell sum

All Fubini bounds below concern the exact represented rectangle
kernels. Their products are genuinely integrable with explicit
finite-support majorants. A scale-sum cross product has uniformly
bounded row and column absolute integrals by the true scale band
bound; the exact kernel can be expanded into its finite cell pairs.
This is the nonoscillatory half of the Schur step in Lemma 4.8.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

theorem finiteKernelComposition_scalar_integrable_dot (D E : FiniteRectKernelDot) (z : ℝ×ℝ) :
    Integrable (fun y => D.K (z.1,y)*E.K (y,z.2)) := by
  let A := D.input.indicator (fun _y : ℝ => D.M*E.M)
  have hA : Integrable A := (integrable_indicator_iff D.inputMeasurable).2
    (integrableOn_const D.inputFinite)
  have hF : Measurable (fun y => D.K (z.1,y)*E.K (y,z.2)) :=
    (D.measurable.comp measurable_prodMk_left).mul
      (E.measurable.comp measurable_prodMk_right)
  apply hA.mono' hF.aestronglyMeasurable
  filter_upwards with y
  rw [norm_mul]
  by_cases hy : y∈D.input
  · rw [show A y=D.M*E.M from Set.indicator_of_mem hy _]
    exact mul_le_mul (D.cap (z.1,y)) (E.cap (y,z.2)) (norm_nonneg _) D.Mnonneg
  · rw [D.support (z.1,y) (Or.inr hy),norm_zero,zero_mul,
      show A y=0 from Set.indicator_of_notMem hy _]

theorem finiteKernelComposition_abs_prod_integrable_dot (D E : FiniteRectKernelDot) (x : ℝ) :
    Integrable (fun p : ℝ×ℝ => ‖D.K (x,p.1)‖*‖E.K (p.1,p.2)‖)
      ((volume : Measure ℝ).prod volume) := by
  let a := D.input.indicator (fun _ : ℝ => D.M)
  let b := E.input.indicator (fun _ : ℝ => E.M)
  have ha : Integrable a := (integrable_indicator_iff D.inputMeasurable).2
    (integrableOn_const D.inputFinite)
  have hb : Integrable b := (integrable_indicator_iff E.inputMeasurable).2
    (integrableOn_const E.inputFinite)
  have hF : Measurable (fun p : ℝ×ℝ => ‖D.K (x,p.1)‖*‖E.K p‖) :=
    ((D.measurable.comp (measurable_prodMk_left.comp measurable_fst)).norm).mul
      E.measurable.norm
  apply (ha.mul_prod hb).mono' hF.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases hy : z.1∈D.input
  · by_cases hz : z.2∈E.input
    · rw [show a z.1=D.M from Set.indicator_of_mem hy _,
        show b z.2=E.M from Set.indicator_of_mem hz _]
      exact mul_le_mul (D.cap (x,z.1)) (E.cap z) (norm_nonneg _) D.Mnonneg
    · rw [E.support z (Or.inr hz),norm_zero,mul_zero,
        show b z.2=0 from Set.indicator_of_notMem hz _,mul_zero]
  · rw [D.support (x,z.1) (Or.inr hy),norm_zero,zero_mul,
      show a z.1=0 from Set.indicator_of_notMem hy _,zero_mul]

theorem finiteKernelComposition_row_bound_dot (D E : FiniteRectKernelDot)
    {RD RE : ℝ} (hRE : 0≤RE)
    (hD : ∀ x,(∫ y,‖D.K (x,y)‖)≤RD)
    (hE : ∀ y,(∫ z,‖E.K (y,z)‖)≤RE) (x : ℝ) :
    (∫ z,‖(finiteKernelCompositionDataDot D E).K (x,z)‖)≤RD*RE := by
  let F : ℝ→ℝ→ℝ := fun y z=>‖D.K (x,y)‖*‖E.K (y,z)‖
  have hI : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod volume) :=
    finiteKernelComposition_abs_prod_integrable_dot D E x
  have hInner : Integrable (fun z=>∫ y,F y z) := hI.integral_prod_right
  have hOuter : Integrable (fun y=>∫ z,F y z) := hI.integral_prod_left
  have hRep : (fun y=>∫ z,F y z) =
      (fun y=>‖D.K (x,y)‖*(∫ z,‖E.K (y,z)‖)) := by
    funext y
    exact integral_const_mul _ _
  calc
    _ ≤ ∫ z,∫ y,F y z := by
      apply integral_mono (finiteKernel_row_bound_dot (finiteKernelCompositionDataDot D E) x).1 hInner
      intro z
      change ‖∫ y,D.K (x,y)*E.K (y,z)‖≤∫ y,‖D.K (x,y)‖*‖E.K (y,z)‖
      simpa only [norm_mul] using (norm_integral_le_integral_norm
        (fun y=>D.K (x,y)*E.K (y,z)))
    _ = ∫ y,∫ z,F y z := (integral_integral_swap hI).symm
    _ = ∫ y,‖D.K (x,y)‖*(∫ z,‖E.K (y,z)‖) := by rw [hRep]
    _ ≤ ∫ y,‖D.K (x,y)‖*RE := by
      apply integral_mono (hRep ▸ hOuter) ((finiteKernel_row_bound_dot D x).1.mul_const RE)
      intro y
      exact mul_le_mul_of_nonneg_left (hE y) (norm_nonneg _)
    _ = (∫ y,‖D.K (x,y)‖)*RE := integral_mul_const _ _
    _ ≤ RD*RE := mul_le_mul_of_nonneg_right (hD x) hRE

/-- Exact transposed conjugate of the composition kernel is the
reverse-order composition of transposed conjugate kernels. -/
theorem finiteKernelComposition_adjoint_value_dot (D E : FiniteRectKernelDot)
    (z : ℝ×ℝ) :
    (finiteKernelCompositionDataDot (finiteKernelAdjointDataDot E)
      (finiteKernelAdjointDataDot D)).K z=
    conj ((finiteKernelCompositionDataDot D E).K z.swap) := by
  change (∫ y,conj (E.K (y,z.1))*conj (D.K (z.2,y)))=
    conj (∫ y,D.K (z.2,y)*E.K (y,z.1))
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_mul,mul_comm]

theorem finiteKernelComposition_rowColumn_bound_dot (D E : FiniteRectKernelDot)
    {RD CD RE CE : ℝ} (hRE : 0≤RE) (hCD : 0≤CD)
    (hDrow : ∀ x,(∫ y,‖D.K (x,y)‖)≤RD)
    (hDcol : ∀ y,(∫ x,‖D.K (x,y)‖)≤CD)
    (hErow : ∀ x,(∫ y,‖E.K (x,y)‖)≤RE)
    (hEcol : ∀ y,(∫ x,‖E.K (x,y)‖)≤CE) :
    (∀ x,(∫ z,‖(finiteKernelCompositionDataDot D E).K (x,z)‖)≤RD*RE) ∧
    (∀ z,(∫ x,‖(finiteKernelCompositionDataDot D E).K (x,z)‖)≤CD*CE) := by
  refine ⟨finiteKernelComposition_row_bound_dot D E hRE hDrow hErow,?_⟩
  intro z
  have hER : ∀ x,(∫ y,‖(finiteKernelAdjointDataDot E).K (x,y)‖)≤CE := by
    intro x
    simpa only [finiteKernelAdjointDataDot,Prod.swap,Complex.norm_conj] using hEcol x
  have hDR : ∀ x,(∫ y,‖(finiteKernelAdjointDataDot D).K (x,y)‖)≤CD := by
    intro x
    simpa only [finiteKernelAdjointDataDot,Prod.swap,Complex.norm_conj] using hDcol x
  have hh := finiteKernelComposition_row_bound_dot
    (finiteKernelAdjointDataDot E) (finiteKernelAdjointDataDot D) hCD hER hDR z
  simp_rw [finiteKernelComposition_adjoint_value_dot,Prod.swap,Complex.norm_conj] at hh
  simpa only [mul_comm CE CD] using hh

/-- The kernel of the actual finite cross-scale sum product is
exactly the sum of literal scalar cell-pair product integrals. -/
theorem finiteKernelCompositionSum_adjoint_value_dot {ι κ : Type*}
    (S : Finset ι) (T : Finset κ) (D : ι→FiniteRectKernelDot)
    (E : κ→FiniteRectKernelDot) (z : ℝ×ℝ) :
    (finiteKernelCompositionDataDot (finiteKernelSumDataDot S D)
      (finiteKernelAdjointDataDot (finiteKernelSumDataDot T E))).K z=
      ∑ i∈S,∑ j∈T,(finiteKernelCompositionDataDot (D i)
        (finiteKernelAdjointDataDot (E j))).K z := by
  change (∫ y,(∑ i∈S,(D i).K (z.1,y))*conj (∑ j∈T,(E j).K (z.2,y)))=
    ∑ i∈S,∑ j∈T,(∫ y,(D i).K (z.1,y)*conj ((E j).K (z.2,y)))
  simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  have hInt (i : ι) (j : κ) :
      Integrable (fun y=>(D i).K (z.1,y)*conj ((E j).K (z.2,y))) :=
    finiteKernelComposition_scalar_integrable_dot (D i) (finiteKernelAdjointDataDot (E j)) z
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum T (fun j _ => hInt i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum T (fun j _ => hInt i j)

#print axioms finiteKernelComposition_scalar_integrable_dot
#print axioms finiteKernelComposition_abs_prod_integrable_dot
#print axioms finiteKernelComposition_row_bound_dot
#print axioms finiteKernelComposition_adjoint_value_dot
#print axioms finiteKernelComposition_rowColumn_bound_dot
#print axioms finiteKernelCompositionSum_adjoint_value_dot
end Wigner.PaperOneTrapasso
