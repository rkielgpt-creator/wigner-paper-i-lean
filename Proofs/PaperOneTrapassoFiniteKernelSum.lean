module
public import PaperOneTrapassoFiniteKernelComposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Literal finite sums of bounded rectangular kernels

Finite unions preserve genuine finite measure support. The represented
operator of the finite sum is the actual sum of operators, by row
integrability, finite Bochner integral additivity and a.e. equality
of L² representatives. A separate disjoint-nonzero lemma keeps the
single-cell pointwise bound, rather than multiplying by the number
of cells. This gives the exact scale-summed operator in Lemma 4.8.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open scoped ENNReal
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def finiteKernelSumDataDot {ι : Type*} (S : Finset ι)
    (D : ι→FiniteRectKernelDot) : FiniteRectKernelDot where
  K z := ∑ i∈S,(D i).K z
  output := ⋃ i∈S,(D i).output
  input := ⋃ i∈S,(D i).input
  outputMeasurable := S.measurableSet_biUnion fun i _ => (D i).outputMeasurable
  inputMeasurable := S.measurableSet_biUnion fun i _ => (D i).inputMeasurable
  outputFinite := ne_of_lt ((measure_biUnion_finset_le (μ := volume) S
    (fun i => (D i).output)).trans_lt (ENNReal.sum_lt_top.mpr fun i _ =>
      lt_top_iff_ne_top.mpr (D i).outputFinite))
  inputFinite := ne_of_lt ((measure_biUnion_finset_le (μ := volume) S
    (fun i => (D i).input)).trans_lt (ENNReal.sum_lt_top.mpr fun i _ =>
      lt_top_iff_ne_top.mpr (D i).inputFinite))
  measurable := S.measurable_sum fun i _ => (D i).measurable
  M := ∑ i∈S,(D i).M
  Mnonneg := Finset.sum_nonneg fun i _ => (D i).Mnonneg
  cap z := (norm_sum_le S (fun i => (D i).K z)).trans
    (Finset.sum_le_sum fun i _ => (D i).cap z)
  support z hz := by
    apply Finset.sum_eq_zero
    intro i hi
    exact (D i).support z (hz.elim
      (fun hx => Or.inl fun h => hx (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩))
      (fun hy => Or.inr fun h => hy (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,h⟩⟩)))

/-- The actual kernel of a finite sum uses the same row integral. -/
theorem finiteKernelAct_sum_dot {ι : Type*} (S : Finset ι)
    (D : ι→FiniteRectKernelDot) (u : ℝ→ℂ)
    (huM : Measurable u) (hu : MemLp u 2 volume) (x : ℝ) :
    finiteKernelActDot (finiteKernelSumDataDot S D) u x=
      ∑ i∈S,finiteKernelActDot (D i) u x := by
  unfold finiteKernelActDot
  change (∫ y,(∑ i∈S,(D i).K (x,y))*u y)=_
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum S (fun i _ => finiteKernel_row_integrable_dot (D i) u huM hu x)

/-- Equality of the actual represented finite sum with the sum of
actual operators; no composition representation is postulated. -/
theorem finiteKernelOperator_sum_dot {ι : Type*} (S : Finset ι)
    (D : ι→FiniteRectKernelDot) :
    finiteKernelOperatorDot (finiteKernelSumDataDot S D)=
      ∑ i∈S,finiteKernelOperatorDot (D i) := by
  apply ContinuousLinearMap.ext
  intro u
  simp [finiteKernelOperator_apply_dot]
  let U := kernelL2MeasurableRepDot u
  have hEach : (∑ i∈S,((finiteKernelToL2Dot (D i) u : PhysicalKernelL2Dot) : ℝ→ℂ))
      =ᵐ[volume] ∑ i∈S,(fun x => finiteKernelActDot (D i) U x) :=
    eventuallyEq_sum fun i _ => finiteKernelToL2_ae_dot (D i) u
  apply Lp.ext
  filter_upwards [finiteKernelToL2_ae_dot (finiteKernelSumDataDot S D) u,
    Lp.coeFn_finsetSum S (fun i => finiteKernelToL2Dot (D i) u),hEach] with x hA hB hC
  rw [hA,hB,hC]
  simpa only [Finset.sum_apply] using
    finiteKernelAct_sum_dot S D U (kernelL2Rep_measurable_dot u) (kernelL2Rep_memLp_dot u) x

/-- If at most one term can be nonzero, the sum retains the
single-cell modulus bound. -/
theorem finiteKernelSum_unique_bound_dot {ι : Type*} (S : Finset ι)
    (D : ι→FiniteRectKernelDot) (z : ℝ×ℝ) {B : ℝ} (hB : 0≤B)
    (hUnique : ∀ i∈S,∀ j∈S,(D i).K z≠0 → (D j).K z≠0 → i=j)
    (hCap : ∀ i∈S,‖(D i).K z‖≤B) :
    ‖(finiteKernelSumDataDot S D).K z‖≤B := by
  classical
  change ‖∑ i∈S,(D i).K z‖≤B
  by_cases hEx : ∃ i∈S,(D i).K z≠0
  · obtain ⟨i,hi,hn⟩ := hEx
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact hCap i hi
    · intro j hj hji
      by_contra hnj
      exact hji (hUnique j hj i hi hnj hn)
  · have h0 : (∑ i∈S,(D i).K z)=0 := Finset.sum_eq_zero fun i hi =>
      not_ne_iff.mp (fun h => hEx ⟨i,hi,h⟩)
    rw [h0,norm_zero]
    exact hB

/-- Row/column absolute integral of a true band-supported kernel.
Both bands are intervals of exact length R; no finite-rectangle
width estimate is substituted. -/
theorem finiteKernel_band_rowColumn_dot (D : FiniteRectKernelDot)
    {R B : ℝ} (hR : 0<R) (hB : 0≤B)
    (hCap : ∀ z,‖D.K z‖≤B)
    (hBand : ∀ z,z.1-z.2∉Ico R (2*R) → D.K z=0) :
    (∀ x,(∫ y,‖D.K (x,y)‖)≤R*B) ∧
    (∀ y,(∫ x,‖D.K (x,y)‖)≤R*B) := by
  constructor
  · intro x
    let A := Ioc (x-2*R) (x-R)
    have hm : MeasurableSet A := measurableSet_Ioc
    have hfin : (volume : Measure ℝ) A≠∞ :=
      ne_of_lt (measure_Ioc_lt_top : volume (Ioc (x-2*R) (x-R))<∞)
    have hI : Integrable (A.indicator (fun _y : ℝ => B)) :=
      (integrable_indicator_iff hm).2 (integrableOn_const hfin)
    have hp (y : ℝ) : ‖D.K (x,y)‖≤A.indicator (fun _y : ℝ => B) y := by
      by_cases hy : y∈A
      · rw [Set.indicator_of_mem hy]
        exact hCap _
      · have hh : x-y∉Ico R (2*R) := by
          intro hh
          exact hy ⟨by linarith [hh.2],by linarith [hh.1]⟩
        rw [hBand (x,y) hh,norm_zero,Set.indicator_of_notMem hy]
    calc
      _ ≤ ∫ y,A.indicator (fun _y : ℝ => B) y :=
        integral_mono (finiteKernel_row_bound_dot D x).1 hI hp
      _ = _ := by
        rw [integral_indicator hm,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
        change volume.real (Ioc (x-2*R) (x-R))*B=R*B
        rw [Real.volume_real_Ioc_of_le (by linarith : x-2*R≤x-R)]
        ring
  · intro y
    let A := Ico (y+R) (y+2*R)
    have hm : MeasurableSet A := measurableSet_Ico
    have hfin : (volume : Measure ℝ) A≠∞ :=
      ne_of_lt (measure_Ico_lt_top : volume (Ico (y+R) (y+2*R))<∞)
    have hI : Integrable (A.indicator (fun _x : ℝ => B)) :=
      (integrable_indicator_iff hm).2 (integrableOn_const hfin)
    have hp (x : ℝ) : ‖D.K (x,y)‖≤A.indicator (fun _x : ℝ => B) x := by
      by_cases hx : x∈A
      · rw [Set.indicator_of_mem hx]
        exact hCap _
      · have hh : x-y∉Ico R (2*R) := by
          intro hh
          exact hx ⟨by linarith [hh.1],by linarith [hh.2]⟩
        rw [hBand (x,y) hh,norm_zero,Set.indicator_of_notMem hx]
    calc
      _ ≤ ∫ x,A.indicator (fun _x : ℝ => B) x :=
        integral_mono (finiteKernel_column_bound_dot D y).1 hI hp
      _ = _ := by
        rw [integral_indicator hm,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
        change volume.real (Ico (y+R) (y+2*R))*B=R*B
        rw [Real.volume_real_Ico_of_le (by linarith : y+R≤y+2*R)]
        ring

#print axioms finiteKernelAct_sum_dot
#print axioms finiteKernelOperator_sum_dot
#print axioms finiteKernelSum_unique_bound_dot
#print axioms finiteKernel_band_rowColumn_dot
end Wigner.PaperOneTrapasso
