module
public import PaperOneTrapassoSchurPair
public import PaperOneTrapassoL2Energy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Actual finite-rectangle kernel action on physical L²

An elementary construction of the L² action of a measurable
complex kernel with finite rectangular support and bounded modulus.
No assumed operator implementation is introduced. The action is the
literal Bochner row integral; integrability and the L² representative
are proved from finite support and the supplied bound. This is the
common operator construction needed for the finite long cells and
their scalar product kernels in Trapasso Lemma 4.7.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open MeasureTheory Set
open scoped ComplexConjugate ENNReal
attribute [local instance] Classical.propDecidable

abbrev PhysicalKernelL2Dot := Lp ℂ 2 (volume : Measure ℝ)

structure FiniteRectKernelDot where
  K : ℝ×ℝ→ℂ
  output : Set ℝ
  input : Set ℝ
  outputMeasurable : MeasurableSet output
  inputMeasurable : MeasurableSet input
  outputFinite : (volume : Measure ℝ) output ≠ ∞
  inputFinite : (volume : Measure ℝ) input ≠ ∞
  measurable : Measurable K
  M : ℝ
  Mnonneg : 0≤M
  cap : ∀ z : ℝ×ℝ,‖K z‖≤M
  support : ∀ z : ℝ×ℝ,z.1∉output ∨ z.2∉input → K z=0

/-- Exact measurable representative of an actual L² equivalence
class. Subsequent action is independent of any representative. -/
def kernelL2MeasurableRepDot (u : PhysicalKernelL2Dot) : ℝ→ℂ :=
  (Lp.aestronglyMeasurable u).mk u

theorem kernelL2Rep_measurable_dot (u : PhysicalKernelL2Dot) :
    Measurable (kernelL2MeasurableRepDot u) :=
  (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable

theorem kernelL2Rep_ae_dot (u : PhysicalKernelL2Dot) :
    (u:ℝ→ℂ)=ᵐ[volume] kernelL2MeasurableRepDot u :=
  (Lp.aestronglyMeasurable u).ae_eq_mk

theorem kernelL2Rep_memLp_dot (u : PhysicalKernelL2Dot) :
    MemLp (kernelL2MeasurableRepDot u) 2 volume :=
  MemLp.ae_eq (kernelL2Rep_ae_dot u) (Lp.memLp u)

theorem kernelL2Rep_toLp_dot (u : PhysicalKernelL2Dot) :
    (kernelL2Rep_memLp_dot u).toLp (kernelL2MeasurableRepDot u)=u :=
  Lp.ext ((kernelL2Rep_memLp_dot u).coeFn_toLp.trans (kernelL2Rep_ae_dot u).symm)

def finiteKernelActDot (D : FiniteRectKernelDot) (u : ℝ→ℂ) (x : ℝ) : ℂ :=
  ∫ y,D.K (x,y)*u y

/-- Actual row integrability for an arbitrary measurable L² input.
The finite-set localization, not a separate L¹ hypothesis, gives the
integrable majorant. -/
theorem finiteKernel_row_integrable_dot (D : FiniteRectKernelDot)
    (u : ℝ→ℂ) (huM : Measurable u) (hu : MemLp u 2 volume) (x : ℝ) :
    Integrable (fun y => D.K (x,y)*u y) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict D.input) :=
    isFiniteMeasure_restrict.2 D.inputFinite
  have hI : IntegrableOn u D.input := (hu.restrict D.input).integrable (by norm_num)
  have hMajor : Integrable (D.input.indicator (fun y => D.M*‖u y‖)) :=
    (integrable_indicator_iff D.inputMeasurable).2 (hI.norm.const_mul D.M)
  apply hMajor.mono' ((D.measurable.comp measurable_prodMk_left).mul huM).aestronglyMeasurable
  filter_upwards with y
  change ‖D.K (x,y)*u y‖ ≤ D.input.indicator (fun y=>D.M*‖u y‖) y
  rw [norm_mul]
  by_cases hy : y∈D.input
  · rw [Set.indicator_of_mem hy]
    exact mul_le_mul_of_nonneg_right (D.cap (x,y)) (norm_nonneg _)
  · rw [D.support (x,y) (Or.inr hy),norm_zero,zero_mul,Set.indicator_of_notMem hy]

/-- The integral action is genuinely measurable for a measurable input. -/
theorem finiteKernelAct_measurable_dot (D : FiniteRectKernelDot) (u : ℝ→ℂ)
    (huM : Measurable u) : Measurable (finiteKernelActDot D u) := by
  have hM : Measurable (fun z : ℝ×ℝ => D.K z * u z.2) :=
    D.measurable.mul (huM.comp measurable_snd)
  exact hM.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise actual integral bound on the finite output set and zero
outside the output support. -/
theorem finiteKernelAct_pointwise_bound_dot (D : FiniteRectKernelDot) (u : ℝ→ℂ)
    (huM : Measurable u) (hu : MemLp u 2 volume) (x : ℝ) :
    ‖finiteKernelActDot D u x‖≤
      D.output.indicator (fun _x => D.M*(∫ y in D.input,‖u y‖)) x := by
  by_cases hx : x∈D.output
  · rw [Set.indicator_of_mem hx]
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict D.input) :=
      isFiniteMeasure_restrict.2 D.inputFinite
    have hI : IntegrableOn u D.input := (hu.restrict D.input).integrable (by norm_num)
    have hMajor : Integrable (D.input.indicator (fun y => D.M*‖u y‖)) :=
      (integrable_indicator_iff D.inputMeasurable).2 (hI.norm.const_mul D.M)
    unfold finiteKernelActDot
    calc
      _ ≤ ∫ y,‖D.K (x,y)*u y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y,D.input.indicator (fun y=>D.M*‖u y‖) y := by
        apply integral_mono (finiteKernel_row_integrable_dot D u huM hu x).norm hMajor
        intro y
        change ‖D.K (x,y)*u y‖ ≤ D.input.indicator (fun y=>D.M*‖u y‖) y
        rw [norm_mul]
        by_cases hy : y∈D.input
        · rw [Set.indicator_of_mem hy]
          exact mul_le_mul_of_nonneg_right (D.cap (x,y)) (norm_nonneg _)
        · rw [D.support (x,y) (Or.inr hy),norm_zero,zero_mul,Set.indicator_of_notMem hy]
      _ = _ := by rw [integral_indicator D.inputMeasurable,integral_const_mul]
  · rw [Set.indicator_of_notMem hx]
    have hZero : finiteKernelActDot D u x=0 := by
      unfold finiteKernelActDot
      have h : (fun y => D.K (x,y)*u y)=(fun _y => (0:ℂ)) := by
        funext y
        rw [D.support (x,y) (Or.inl hx),zero_mul]
      rw [h,integral_zero]
    rw [hZero,norm_zero]

/-- Actual L² class of the row integral, from finite support. -/
theorem finiteKernelAct_memLp_dot (D : FiniteRectKernelDot) (u : ℝ→ℂ)
    (huM : Measurable u) (hu : MemLp u 2 volume) :
    MemLp (finiteKernelActDot D u) 2 volume := by
  let C := D.M*(∫ y in D.input,‖u y‖)
  have hMaj : MemLp (D.output.indicator (fun _x => C)) 2 volume :=
    memLp_indicator_const 2 D.outputMeasurable.nullMeasurableSet C (Or.inr D.outputFinite)
  exact hMaj.mono' (finiteKernelAct_measurable_dot D u huM).aestronglyMeasurable
    (Filter.Eventually.of_forall (finiteKernelAct_pointwise_bound_dot D u huM hu))

/-- The actual row integral is invariant under almost-everywhere
change of the input representative, at each output x. -/
theorem finiteKernelAct_ae_congr_dot (D : FiniteRectKernelDot) {u v : ℝ→ℂ}
    (h : u=ᵐ[volume] v) (x : ℝ) : finiteKernelActDot D u x=finiteKernelActDot D v x := by
  unfold finiteKernelActDot
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

theorem finiteKernelAct_add_dot (D : FiniteRectKernelDot) {u v : ℝ→ℂ}
    (huM : Measurable u) (hvM : Measurable v) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (x : ℝ) : finiteKernelActDot D (u+v) x=finiteKernelActDot D u x+finiteKernelActDot D v x := by
  unfold finiteKernelActDot
  calc
    _ = ∫ y,D.K (x,y)*u y+D.K (x,y)*v y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply,mul_add]
    _ = _ := integral_add (finiteKernel_row_integrable_dot D u huM hu x)
      (finiteKernel_row_integrable_dot D v hvM hv x)

theorem finiteKernelAct_smul_dot (D : FiniteRectKernelDot) (c : ℂ) (u : ℝ→ℂ) (x : ℝ) :
    finiteKernelActDot D (c • u) x=c*finiteKernelActDot D u x := by
  unfold finiteKernelActDot
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp only [Pi.smul_apply,smul_eq_mul]; ring

/-- The actual output L² equivalence class of the literal row integral. -/
def finiteKernelToL2Dot (D : FiniteRectKernelDot) (u : PhysicalKernelL2Dot) : PhysicalKernelL2Dot :=
  (finiteKernelAct_memLp_dot D (kernelL2MeasurableRepDot u)
    (kernelL2Rep_measurable_dot u) (kernelL2Rep_memLp_dot u)).toLp
      (finiteKernelActDot D (kernelL2MeasurableRepDot u))

theorem finiteKernelToL2_ae_dot (D : FiniteRectKernelDot) (u : PhysicalKernelL2Dot) :
    (finiteKernelToL2Dot D u:ℝ→ℂ)=ᵐ[volume]
      finiteKernelActDot D (kernelL2MeasurableRepDot u) :=
  MemLp.coeFn_toLp _

/-- Actual linearity in the equivalence classes follows from literal
row-integral linearity and representative independence. -/
def finiteKernelLinearMapDot (D : FiniteRectKernelDot) : PhysicalKernelL2Dot→ₗ[ℂ]PhysicalKernelL2Dot where
  toFun := finiteKernelToL2Dot D
  map_add' u v := by
    apply Lp.ext
    have hRep : kernelL2MeasurableRepDot (u+v)=ᵐ[volume]
      kernelL2MeasurableRepDot u+kernelL2MeasurableRepDot v :=
      (kernelL2Rep_ae_dot (u+v)).symm.trans
        ((Lp.coeFn_add u v).trans ((kernelL2Rep_ae_dot u).add (kernelL2Rep_ae_dot v)))
    filter_upwards [finiteKernelToL2_ae_dot D (u+v),finiteKernelToL2_ae_dot D u,
      finiteKernelToL2_ae_dot D v,Lp.coeFn_add (finiteKernelToL2Dot D u) (finiteKernelToL2Dot D v)]
      with x hsum hu hv hadd
    rw [hsum,finiteKernelAct_ae_congr_dot D hRep x,
      finiteKernelAct_add_dot D (kernelL2Rep_measurable_dot u) (kernelL2Rep_measurable_dot v)
        (kernelL2Rep_memLp_dot u) (kernelL2Rep_memLp_dot v),hadd]
    simp only [Pi.add_apply,hu,hv]
  map_smul' c u := by
    apply Lp.ext
    have hRep : kernelL2MeasurableRepDot (c • u)=ᵐ[volume] c • kernelL2MeasurableRepDot u :=
      by
        filter_upwards [kernelL2Rep_ae_dot (c • u),Lp.coeFn_smul c u,kernelL2Rep_ae_dot u] with x h₁ h₂ h₃
        rw [← h₁,h₂]
        simp only [Pi.smul_apply,h₃]
    filter_upwards [finiteKernelToL2_ae_dot D (c • u),finiteKernelToL2_ae_dot D u,
      Lp.coeFn_smul c (finiteKernelToL2Dot D u)] with x hc hu hmul
    simp only [RingHom.id_apply]
    rw [hc,finiteKernelAct_ae_congr_dot D hRep x,finiteKernelAct_smul_dot D c,
      hmul]
    simp only [Pi.smul_apply,smul_eq_mul,hu]

#print axioms kernelL2Rep_measurable_dot
#print axioms kernelL2Rep_ae_dot
#print axioms kernelL2Rep_memLp_dot
#print axioms kernelL2Rep_toLp_dot
#print axioms finiteKernel_row_integrable_dot
#print axioms finiteKernelAct_measurable_dot
#print axioms finiteKernelAct_pointwise_bound_dot
#print axioms finiteKernelAct_memLp_dot
#print axioms finiteKernelAct_ae_congr_dot
#print axioms finiteKernelAct_add_dot
#print axioms finiteKernelAct_smul_dot
#print axioms finiteKernelToL2_ae_dot
#print axioms finiteKernelLinearMapDot
end Wigner.PaperOneTrapasso
