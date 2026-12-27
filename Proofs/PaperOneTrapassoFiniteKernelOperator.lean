module
public import PaperOneTrapassoFiniteKernelAction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Actual finite kernel L² bounded operator and adjoint

From the literal row integral constructed in the preceding module,
the actual Hilbert-space pairing is the measurable product integral.
The verified Schur estimate controls the true norm of this operator
with actual row and column integrals. The adjoint is the transposed
conjugated literal kernel. This is the needed operator-level bridge
for the long-cell T T* analysis, not a hypothesized representation.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- True transposed conjugate kernel with finite support exchanged. -/
def finiteKernelAdjointDataDot (D : FiniteRectKernelDot) : FiniteRectKernelDot where
  K z := conj (D.K z.swap)
  output := D.input
  input := D.output
  outputMeasurable := D.inputMeasurable
  inputMeasurable := D.outputMeasurable
  outputFinite := D.inputFinite
  inputFinite := D.outputFinite
  measurable := Complex.continuous_conj.measurable.comp (D.measurable.comp measurable_swap)
  M := D.M
  Mnonneg := D.Mnonneg
  cap z := by simpa only [Complex.norm_conj] using D.cap z.swap
  support z hz := by
    have hh : z.swap.1∉D.output ∨ z.swap.2∉D.input :=
      hz.elim (fun h => Or.inr h) (fun h => Or.inl h)
    rw [D.support z.swap hh,map_zero]

/-- The crude row bound follows from the actual compact support
and actual pointwise modulus bound. -/
theorem finiteKernel_row_bound_dot (D : FiniteRectKernelDot) (x : ℝ) :
    Integrable (fun y => ‖D.K (x,y)‖) ∧
      (∫ y,‖D.K (x,y)‖)≤(volume : Measure ℝ).real D.input*D.M := by
  have hMajor : Integrable (D.input.indicator (fun _y : ℝ => D.M)) :=
    (integrable_indicator_iff D.inputMeasurable).2 (integrableOn_const D.inputFinite)
  have hPoint (y : ℝ) :
      ‖D.K (x,y)‖≤D.input.indicator (fun _y : ℝ => D.M) y := by
    by_cases hy : y∈D.input
    · rw [Set.indicator_of_mem hy]
      exact D.cap (x,y)
    · rw [D.support (x,y) (Or.inr hy),norm_zero,Set.indicator_of_notMem hy]
  have hI : Integrable (fun y => ‖D.K (x,y)‖) :=
    hMajor.mono' (D.measurable.norm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hPoint y)
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ y,D.input.indicator (fun _y : ℝ => D.M) y :=
      integral_mono hI hMajor hPoint
    _ = _ := by rw [integral_indicator D.inputMeasurable,integral_const,smul_eq_mul,
      measureReal_restrict_apply_univ]

theorem finiteKernel_column_bound_dot (D : FiniteRectKernelDot) (y : ℝ) :
    Integrable (fun x => ‖D.K (x,y)‖) ∧
      (∫ x,‖D.K (x,y)‖)≤(volume : Measure ℝ).real D.output*D.M := by
  simpa only [finiteKernelAdjointDataDot,Prod.swap_prod_mk,Complex.norm_conj] using
    finiteKernel_row_bound_dot (finiteKernelAdjointDataDot D) y

/-- The actual row-integral L² map realizes the literal full
sesquilinear product integral. Product Fubini uses the actual Schur
integrability theorem for the two real L² test functions. -/
theorem finiteKernel_inner_pair_dot (D : FiniteRectKernelDot) (u v : PhysicalKernelL2Dot) :
    inner ℂ v (finiteKernelToL2Dot D u)=
      schurPairDot volume volume D.K (kernelL2MeasurableRepDot u) (kernelL2MeasurableRepDot v) := by
  let U := kernelL2MeasurableRepDot u
  let V := kernelL2MeasurableRepDot v
  have hU := kernelL2Rep_memLp_dot u
  have hV := kernelL2Rep_memLp_dot v
  have hI := (schur_pair_bound_dot volume volume D.K U V D.measurable
    (kernelL2Rep_measurable_dot u) (kernelL2Rep_measurable_dot v)
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU)
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV)
    (mul_nonneg measureReal_nonneg D.Mnonneg) (mul_nonneg measureReal_nonneg D.Mnonneg)
    (fun x => (finiteKernel_row_bound_dot D x).1)
    (fun y => (finiteKernel_column_bound_dot D y).1)
    (fun x => (finiteKernel_row_bound_dot D x).2)
    (fun y => (finiteKernel_column_bound_dot D y).2)).1
  rw [L2.inner_def]
  calc
    _ = ∫ x,conj (V x)*(finiteKernelActDot D U x) := by
      apply integral_congr_ae
      filter_upwards [kernelL2Rep_ae_dot v,finiteKernelToL2_ae_dot D u] with x hv hu
      rw [RCLike.inner_apply',hv,hu]
    _ = ∫ x,∫ y,conj (V x)*D.K (x,y)*U y := by
      apply integral_congr_ae
      filter_upwards with x
      unfold finiteKernelActDot
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring
    _ = _ := (integral_prod (fun z : ℝ×ℝ => conj (V z.1)*D.K z*U z.2) hI).symm

/-- Sharp crude/actual Schur operator bound for arbitrary genuine
row/column modulus caps. Use the actual output itself as the second
L² test and cancel its norm, including the zero case. -/
theorem finiteKernelToL2_norm_of_rowColumn_dot (D : FiniteRectKernelDot)
    {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hRow : ∀ x,(∫ y,‖D.K (x,y)‖)≤R)
    (hCol : ∀ y,(∫ x,‖D.K (x,y)‖)≤C) (u : PhysicalKernelL2Dot) :
    ‖finiteKernelToL2Dot D u‖≤(Real.sqrt R*Real.sqrt C)*‖u‖ := by
  let v := finiteKernelToL2Dot D u
  let U := kernelL2MeasurableRepDot u
  let V := kernelL2MeasurableRepDot v
  have hU := kernelL2Rep_memLp_dot u
  have hV := kernelL2Rep_memLp_dot v
  have hh := (schur_pair_bound_dot volume volume D.K U V D.measurable
    (kernelL2Rep_measurable_dot u) (kernelL2Rep_measurable_dot v)
    ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU)
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV)
    hR hC (fun x => (finiteKernel_row_bound_dot D x).1)
    (fun y => (finiteKernel_column_bound_dot D y).1) hRow hCol).2
  have hPair : schurPairDot volume volume D.K U V=inner ℂ v v :=
    (finiteKernel_inner_pair_dot D u v).symm
  rw [hPair,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hh
  rw [Real.sqrt_mul hR,Real.sqrt_mul hC] at hh
  have hVE : Real.sqrt (∫ x,‖V x‖^2)=‖v‖ :=
    (l2_energy_toLp_dot hV).trans (congrArg norm (kernelL2Rep_toLp_dot v))
  have hUE : Real.sqrt (∫ y,‖U y‖^2)=‖u‖ :=
    (l2_energy_toLp_dot hU).trans (congrArg norm (kernelL2Rep_toLp_dot u))
  rw [hVE,hUE] at hh
  change ‖v‖≤_
  by_cases hz : ‖v‖=0
  · rw [hz]
    positivity
  · have hMul : ‖v‖*‖v‖≤((Real.sqrt R*Real.sqrt C)*‖u‖)*‖v‖ := by
      calc
        _ = ‖v‖^2 := by ring
        _ ≤ (Real.sqrt R*‖v‖)*(Real.sqrt C*‖u‖) := hh
        _ = _ := by ring
    exact le_of_mul_le_mul_right hMul (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

/-- The actual bounded map from the literally defined row integral.
No external existence or selfadjoint assumption. -/
def finiteKernelOperatorDot (D : FiniteRectKernelDot) : PhysicalKernelL2Dot→L[ℂ]PhysicalKernelL2Dot :=
  (finiteKernelLinearMapDot D).mkContinuous
    (Real.sqrt ((volume : Measure ℝ).real D.input*D.M)*
      Real.sqrt ((volume : Measure ℝ).real D.output*D.M))
    (finiteKernelToL2_norm_of_rowColumn_dot D
      (mul_nonneg measureReal_nonneg D.Mnonneg) (mul_nonneg measureReal_nonneg D.Mnonneg)
      (fun x => (finiteKernel_row_bound_dot D x).2)
      (fun y => (finiteKernel_column_bound_dot D y).2))

theorem finiteKernelOperator_apply_dot (D : FiniteRectKernelDot) (u : PhysicalKernelL2Dot) :
    finiteKernelOperatorDot D u=finiteKernelToL2Dot D u := rfl

theorem finiteKernelOperator_pair_dot (D : FiniteRectKernelDot) (u v : PhysicalKernelL2Dot) :
    inner ℂ v (finiteKernelOperatorDot D u)=
      schurPairDot volume volume D.K (kernelL2MeasurableRepDot u) (kernelL2MeasurableRepDot v) :=
  finiteKernel_inner_pair_dot D u v

theorem finiteKernelOperator_norm_dot (D : FiniteRectKernelDot)
    {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hRow : ∀ x,(∫ y,‖D.K (x,y)‖)≤R)
    (hCol : ∀ y,(∫ x,‖D.K (x,y)‖)≤C) :
    ‖finiteKernelOperatorDot D‖≤Real.sqrt R*Real.sqrt C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (finiteKernelToL2_norm_of_rowColumn_dot D hR hC hRow hCol)

/-- The adjoint's pairing is the complex conjugate of the reversed
pairing, by the genuine swap of the two product variables. -/
theorem finiteKernelAdjoint_pair_conj_dot (D : FiniteRectKernelDot) (u v : ℝ→ℂ) :
    schurPairDot volume volume (finiteKernelAdjointDataDot D).K u v =
      conj (schurPairDot volume volume D.K v u) := by
  unfold schurPairDot
  rw [← integral_conj,← integral_prod_swap (fun z : ℝ×ℝ =>
    conj (conj (u z.1)*D.K z*v z.2))]
  apply integral_congr_ae
  filter_upwards with z
  change conj (v z.1)*conj (D.K z.swap)*u z.2 =
    conj (conj (u z.2)*D.K z.swap*v z.1)
  simp only [map_mul,Complex.conj_conj]
  ring

/-- Actual Hilbert adjoint is the actual transposed conjugate kernel. -/
theorem finiteKernelOperator_adjoint_dot (D : FiniteRectKernelDot) :
    (finiteKernelOperatorDot D).adjoint =
      finiteKernelOperatorDot (finiteKernelAdjointDataDot D) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  calc
    _ = inner ℂ (finiteKernelOperatorDot D v) u :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = conj (inner ℂ u (finiteKernelOperatorDot D v)) := (inner_conj_symm _ _).symm
    _ = conj (schurPairDot volume volume D.K (kernelL2MeasurableRepDot v) (kernelL2MeasurableRepDot u)) := by
      rw [finiteKernelOperator_pair_dot]
    _ = schurPairDot volume volume (finiteKernelAdjointDataDot D).K
      (kernelL2MeasurableRepDot u) (kernelL2MeasurableRepDot v) :=
      (finiteKernelAdjoint_pair_conj_dot D _ _).symm
    _ = _ := (finiteKernelOperator_pair_dot (finiteKernelAdjointDataDot D) u v).symm

#print axioms finiteKernel_row_bound_dot
#print axioms finiteKernel_column_bound_dot
#print axioms finiteKernel_inner_pair_dot
#print axioms finiteKernelToL2_norm_of_rowColumn_dot
#print axioms finiteKernelOperator_apply_dot
#print axioms finiteKernelOperator_pair_dot
#print axioms finiteKernelOperator_norm_dot
#print axioms finiteKernelAdjoint_pair_conj_dot
#print axioms finiteKernelOperator_adjoint_dot
end Wigner.PaperOneTrapasso
