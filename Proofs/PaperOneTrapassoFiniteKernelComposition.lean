module
public import PaperOneTrapassoFiniteKernelOperator

@[expose] public section

/-!
# Literal operator composition kernel from finite rectangle actions

For actual finite-rectangle kernels D,E the composition kernel is
the Lebesgue integral of D(x,y)E(y,z). Its finite rectangular
support, measurability and bound are proved, and actual product
Fubini shows equality of the represented bounded Hilbert operators.
No abstract composition-kernel assumption. This supplies the exact
T T* interface for the literal positive long cells.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory ContinuousLinearMap

def finiteKernelCompositionValueDot (D E : FiniteRectKernelDot) (z : ℝ×ℝ) : ℂ :=
  ∫ y,D.K (z.1,y)*E.K (y,z.2)

theorem finiteKernelComposition_measurable_dot (D E : FiniteRectKernelDot) :
    Measurable (finiteKernelCompositionValueDot D E) := by
  have hD : Measurable (fun p : (ℝ×ℝ)×ℝ => D.K (p.1.1,p.2)) :=
    D.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hE : Measurable (fun p : (ℝ×ℝ)×ℝ => E.K (p.2,p.1.2)) :=
    E.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (hD.mul hE).stronglyMeasurable.integral_prod_right'.measurable

theorem finiteKernelComposition_support_dot (D E : FiniteRectKernelDot) (z : ℝ×ℝ)
    (hz : z.1∉D.output ∨ z.2∉E.input) :
    finiteKernelCompositionValueDot D E z=0 := by
  unfold finiteKernelCompositionValueDot
  have h : (fun y => D.K (z.1,y)*E.K (y,z.2))=(fun _y => (0:ℂ)) := by
    funext y
    rcases hz with hx|hz
    · rw [D.support (z.1,y) (Or.inl hx),zero_mul]
    · rw [E.support (y,z.2) (Or.inr hz),mul_zero]
  rw [h,integral_zero]

theorem finiteKernelComposition_value_bound_dot (D E : FiniteRectKernelDot) (z : ℝ×ℝ) :
    ‖finiteKernelCompositionValueDot D E z‖≤
      (volume : Measure ℝ).real D.input*(D.M*E.M) := by
  let C := D.M*E.M
  have hMajor : Integrable (D.input.indicator (fun _y : ℝ => C)) :=
    (integrable_indicator_iff D.inputMeasurable).2 (integrableOn_const D.inputFinite)
  have hF : Measurable (fun y => D.K (z.1,y)*E.K (y,z.2)) :=
    (D.measurable.comp measurable_prodMk_left).mul (E.measurable.comp measurable_prodMk_right)
  have hPoint (y : ℝ) :
      ‖D.K (z.1,y)*E.K (y,z.2)‖≤D.input.indicator (fun _ : ℝ=>C) y := by
    rw [norm_mul]
    by_cases hy : y∈D.input
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul (D.cap (z.1,y)) (E.cap (y,z.2)) (norm_nonneg _) D.Mnonneg
    · rw [D.support (z.1,y) (Or.inr hy),norm_zero,zero_mul,Set.indicator_of_notMem hy]
  have hI : Integrable (fun y => D.K (z.1,y)*E.K (y,z.2)) :=
    hMajor.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hPoint)
  unfold finiteKernelCompositionValueDot
  calc
    _ ≤ ∫ y,‖D.K (z.1,y)*E.K (y,z.2)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,D.input.indicator (fun _ : ℝ=>C) y := integral_mono hI.norm hMajor hPoint
    _ = _ := by rw [integral_indicator D.inputMeasurable,integral_const,
      smul_eq_mul,measureReal_restrict_apply_univ]

/-- The exact composition kernel is another honest finite rectangle
kernel; its supporting sets are the first output and second input. -/
def finiteKernelCompositionDataDot (D E : FiniteRectKernelDot) : FiniteRectKernelDot where
  K := finiteKernelCompositionValueDot D E
  output := D.output
  input := E.input
  outputMeasurable := D.outputMeasurable
  inputMeasurable := E.inputMeasurable
  outputFinite := D.outputFinite
  inputFinite := E.inputFinite
  measurable := finiteKernelComposition_measurable_dot D E
  M := (volume : Measure ℝ).real D.input*(D.M*E.M)
  Mnonneg := mul_nonneg measureReal_nonneg (mul_nonneg D.Mnonneg E.Mnonneg)
  cap := finiteKernelComposition_value_bound_dot D E
  support := finiteKernelComposition_support_dot D E

/-- For actual measurable L² u, the triple kernel at fixed x is
absolutely integrable over (y,z). The majorant uses the finite
middle and input supports, not a formal composition hypothesis. -/
theorem finiteKernelComposition_fubini_integrable_dot (D E : FiniteRectKernelDot)
    (u : ℝ→ℂ) (huM : Measurable u) (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable (fun p : ℝ×ℝ => D.K (x,p.1)*E.K (p.1,p.2)*u p.2)
      ((volume : Measure ℝ).prod volume) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict E.input) :=
    isFiniteMeasure_restrict.2 E.inputFinite
  have huI : IntegrableOn u E.input := (hu.restrict E.input).integrable (by norm_num)
  let a : ℝ→ℝ := D.input.indicator (fun _ => D.M)
  let b : ℝ→ℝ := E.input.indicator (fun z => E.M*‖u z‖)
  have ha : Integrable a :=
    (integrable_indicator_iff D.inputMeasurable).2 (integrableOn_const D.inputFinite)
  have hb : Integrable b :=
    (integrable_indicator_iff E.inputMeasurable).2 (huI.norm.const_mul E.M)
  have hF : Measurable (fun p : ℝ×ℝ => D.K (x,p.1)*E.K p*u p.2) :=
    ((D.measurable.comp (measurable_prodMk_left.comp measurable_fst)).mul E.measurable).mul
      (huM.comp measurable_snd)
  apply (ha.mul_prod hb).mono' hF.aestronglyMeasurable
  filter_upwards with z
  change ‖D.K (x,z.1)*E.K z*u z.2‖≤a z.1*b z.2
  rw [norm_mul,norm_mul]
  by_cases hy : z.1∈D.input
  · by_cases hz : z.2∈E.input
    · rw [show a z.1=D.M from Set.indicator_of_mem hy _,
        show b z.2=E.M*‖u z.2‖ from Set.indicator_of_mem hz _]
      calc
        _ ≤ (D.M*E.M)*‖u z.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (D.cap (x,z.1)) (E.cap z) (norm_nonneg _) D.Mnonneg) (norm_nonneg _)
        _ = _ := by ring
    · rw [E.support z (Or.inr hz),norm_zero,mul_zero,zero_mul,
        show b z.2=0 from Set.indicator_of_notMem hz _,mul_zero]
  · rw [D.support (x,z.1) (Or.inr hy),norm_zero,zero_mul,zero_mul,
      show a z.1=0 from Set.indicator_of_notMem hy _,zero_mul]

/-- Literal row integral composition by actual product Fubini. -/
theorem finiteKernelAct_composition_dot (D E : FiniteRectKernelDot)
    (u : ℝ→ℂ) (huM : Measurable u) (hu : MemLp u 2 volume) (x : ℝ) :
    finiteKernelActDot (finiteKernelCompositionDataDot D E) u x=
      finiteKernelActDot D (finiteKernelActDot E u) x := by
  let F : ℝ→ℝ→ℂ := fun y z => D.K (x,y)*E.K (y,z)*u z
  have hI : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod volume) :=
    finiteKernelComposition_fubini_integrable_dot D E u huM hu x
  change (∫ z,(∫ y,D.K (x,y)*E.K (y,z))*u z)=
    ∫ y,D.K (x,y)*(∫ z,E.K (y,z)*u z)
  calc
    _ = ∫ z,∫ y,F y z := by
      apply integral_congr_ae
      filter_upwards with z
      change (∫ y,D.K (x,y)*E.K (y,z))*u z=∫ y,D.K (x,y)*E.K (y,z)*u z
      exact (integral_mul_const _ _).symm
    _ = ∫ y,∫ z,F y z := (integral_integral_swap hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change (∫ z,D.K (x,y)*E.K (y,z)*u z)=D.K (x,y)*(∫ z,E.K (y,z)*u z)
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by ring

/-- Literal bounded operator composition, with the actual L²
equivalence classes. The output representative of E is equal
almost everywhere to its actual row integral, and D is invariant
under that change of representative. -/
theorem finiteKernelOperator_composition_dot (D E : FiniteRectKernelDot) :
    finiteKernelOperatorDot (finiteKernelCompositionDataDot D E)=
      (finiteKernelOperatorDot D).comp (finiteKernelOperatorDot E) := by
  apply ContinuousLinearMap.ext
  intro u
  change finiteKernelToL2Dot (finiteKernelCompositionDataDot D E) u =
    finiteKernelToL2Dot D (finiteKernelToL2Dot E u)
  let w := finiteKernelToL2Dot E u
  have hRep : kernelL2MeasurableRepDot w=ᵐ[volume]
      finiteKernelActDot E (kernelL2MeasurableRepDot u) :=
    (kernelL2Rep_ae_dot w).symm.trans (finiteKernelToL2_ae_dot E u)
  apply Lp.ext
  filter_upwards [finiteKernelToL2_ae_dot (finiteKernelCompositionDataDot D E) u,
    finiteKernelToL2_ae_dot D w] with x hc hd
  rw [hc,hd,finiteKernelAct_composition_dot D E (kernelL2MeasurableRepDot u)
    (kernelL2Rep_measurable_dot u) (kernelL2Rep_memLp_dot u)]
  exact (finiteKernelAct_ae_congr_dot D hRep x).symm

#print axioms finiteKernelComposition_measurable_dot
#print axioms finiteKernelComposition_support_dot
#print axioms finiteKernelComposition_value_bound_dot
#print axioms finiteKernelCompositionDataDot
#print axioms finiteKernelComposition_fubini_integrable_dot
#print axioms finiteKernelAct_composition_dot
#print axioms finiteKernelOperator_composition_dot
end Wigner.PaperOneTrapasso
