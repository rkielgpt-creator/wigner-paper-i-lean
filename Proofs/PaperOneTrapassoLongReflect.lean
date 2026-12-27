module
public import PaperOneTrapassoLongScaleRow
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section

/-!
# Exact reflection for the reverse actual long products

The reverse product T_s* T_t is the conjugate of the positive
product for the reflected convex graph, evaluated at negated
outer arguments. The equality of literal midpoint filters holds
outside two singleton endpoints in each integration row; we prove
that a.e. equality and use actual measure-preserving real negation.
No operator unitary or transpose relationship is postulated.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory ContinuousLinearMap
open scoped BigOperators ComplexConjugate

def reflectedGraphDot (γ : ℝ→ℝ) : ℝ→ℝ := fun x=>γ (-x)

def reflectedCellStartDot {ι : Type*} (a : ι→ℝ) (s : ℝ) : ι→ℝ := fun i=> -(a i+s)

theorem reflectedGraph_continuous_dot (γ : ℝ→ℝ) (hγ : Continuous γ) :
    Continuous (reflectedGraphDot γ) := hγ.comp continuous_neg

/-- The half-open cell endpoints reverse; the two potentially
different midpoint evaluations in one row are null singletons. -/
theorem positiveLongCell_reflect_ae_dot (γ : ℝ→ℝ) (a b R ε x : ℝ) :
    (fun y=>positiveLongCellKernelDot γ a b R ε y x)=ᵐ[volume]
    (fun y=>positiveLongCellKernelDot (reflectedGraphDot γ) (-b) (-a) R ε (-x) (-y)) := by
  have ha : ∀ᵐ y : ℝ ∂volume,y≠2*a-x := by simp [ae_iff,measure_singleton]
  have hb : ∀ᵐ y : ℝ ∂volume,y≠2*b-x := by simp [ae_iff,measure_singleton]
  filter_upwards [ha,hb] with y hya hyb
  have hma : (y+x)/2≠a := by
    intro h
    exact hya (by linarith)
  have hmb : (y+x)/2≠b := by
    intro h
    exact hyb (by linarith)
  have hMid : (y+x)/2∈Ico a b ↔ ((-x)+(-y))/2∈Ico (-b) (-a) := by
    constructor
    · intro h
      exact ⟨by linarith [h.2],by linarith [lt_of_le_of_ne h.1 hma.symm]⟩
    · intro h
      have hm : (y+x)/2≤b := by linarith [h.1]
      exact ⟨by linarith [h.2],lt_of_le_of_ne hm hmb⟩
  have hSep : -x-(-y)=y-x := by ring
  have hEval : -(((-x)+(-y))/2)=(y+x)/2 := by ring
  unfold positiveLongCellKernelDot
  simp only [hSep,reflectedGraphDot,hEval,← hMid]

/-- Exact reflected finite scale kernel in every integration row. -/
theorem positiveLongScale_reflect_ae_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ)
    (s R ε x : ℝ) (hR : 0<R) :
    (fun y=>(positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) R ε hR).K (y,x))
      =ᵐ[volume]
    (fun y=>(positiveLongScaleDataDot S (reflectedGraphDot γ)
        (reflectedGraph_continuous_dot γ hγ) (reflectedCellStartDot a s)
        (fun i=>reflectedCellStartDot a s i+s) R ε hR).K (-x,-y)) := by
  have hEach (i : ι) :
      (fun y=>positiveLongCellKernelDot γ (a i) (a i+s) R ε y x)=ᵐ[volume]
      (fun y=>positiveLongCellKernelDot (reflectedGraphDot γ) (reflectedCellStartDot a s i)
        (reflectedCellStartDot a s i+s) R ε (-x) (-y)) := by
    have he : reflectedCellStartDot a s i+s= -(a i) := by
      unfold reflectedCellStartDot
      ring
    rw [he]
    exact positiveLongCell_reflect_ae_dot γ (a i) (a i+s) R ε x
  change (fun y=>∑ i∈S,positiveLongCellKernelDot γ (a i) (a i+s) R ε y x)
    =ᵐ[volume] (fun y=>∑ i∈S,positiveLongCellKernelDot (reflectedGraphDot γ)
      (reflectedCellStartDot a s i) (reflectedCellStartDot a s i+s) R ε (-x) (-y))
  filter_upwards [Filter.eventually_all_finset S |>.mpr (fun i _ => hEach i)] with y hy
  exact Finset.sum_congr rfl (fun i hi => hy i hi)

/-- The true reverse product kernel data, corresponding to T_s* T_t. -/
def longScaleReverseDataDot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) : FiniteRectKernelDot :=
  finiteKernelCompositionDataDot
    (finiteKernelAdjointDataDot
      (positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) (N*s) ε (mul_pos hN hs)))
    (positiveLongScaleDataDot T γ hγ c (fun j=>c j+t) (N*t) ε (mul_pos hN ht))

theorem longScaleReverse_reflect_value_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε x z : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    (longScaleReverseDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)=
      conj ((longScaleCrossDataDot S T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
        (reflectedCellStartDot a s) (reflectedCellStartDot c t) s t N ε hs ht hN).K (-x,-z)) := by
  let D := positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) (N*s) ε (mul_pos hN hs)
  let E := positiveLongScaleDataDot T γ hγ c (fun j=>c j+t) (N*t) ε (mul_pos hN ht)
  let DR := positiveLongScaleDataDot S (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
    (reflectedCellStartDot a s) (fun i=>reflectedCellStartDot a s i+s) (N*s) ε (mul_pos hN hs)
  let ER := positiveLongScaleDataDot T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
    (reflectedCellStartDot c t) (fun i=>reflectedCellStartDot c t i+t) (N*t) ε (mul_pos hN ht)
  have hD : (fun y=>D.K (y,x))=ᵐ[volume](fun y=>DR.K (-x,-y)) :=
    positiveLongScale_reflect_ae_dot S γ hγ a s (N*s) ε x (mul_pos hN hs)
  have hE : (fun y=>E.K (y,z))=ᵐ[volume](fun y=>ER.K (-z,-y)) :=
    positiveLongScale_reflect_ae_dot T γ hγ c t (N*t) ε z (mul_pos hN ht)
  change (∫ y,conj (D.K (y,x))*E.K (y,z))=
    conj (∫ y,DR.K (-x,y)*conj (ER.K (-z,y)))
  calc
    _ = ∫ y,conj (DR.K (-x,-y))*ER.K (-z,-y) := by
      apply integral_congr_ae
      filter_upwards [hD,hE] with y hd he
      rw [hd,he]
    _ = ∫ y,conj (DR.K (-x,y))*ER.K (-z,y) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        measurableEmbedding_neg (fun y=>conj (DR.K (-x,y))*ER.K (-z,y))
    _ = _ := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards with y
      simp only [map_mul,starRingEnd_self_apply]

/-- Transfer of the true absolute row bound by real reflection
and complex conjugation. -/
theorem longScaleReverse_reflect_row_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε x : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    (∫ z,‖(longScaleReverseDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)‖)=
    ∫ z,‖(longScaleCrossDataDot S T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
        (reflectedCellStartDot a s) (reflectedCellStartDot c t) s t N ε hs ht hN).K (-x,z)‖ := by
  simp_rw [longScaleReverse_reflect_value_dot,Complex.norm_conj]
  exact integral_neg_eq_self (fun z : ℝ => ‖(longScaleCrossDataDot S T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
    (reflectedCellStartDot a s) (reflectedCellStartDot c t) s t N ε hs ht hN).K (-x,z)‖) volume

theorem longScaleReverse_reflect_column_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε z : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    (∫ x,‖(longScaleReverseDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)‖)=
    ∫ x,‖(longScaleCrossDataDot S T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
        (reflectedCellStartDot a s) (reflectedCellStartDot c t) s t N ε hs ht hN).K (x,-z)‖ := by
  simp_rw [longScaleReverse_reflect_value_dot,Complex.norm_conj]
  exact integral_neg_eq_self (fun x : ℝ => ‖(longScaleCrossDataDot S T (reflectedGraphDot γ) (reflectedGraph_continuous_dot γ hγ)
    (reflectedCellStartDot a s) (reflectedCellStartDot c t) s t N ε hs ht hN).K (x,-z)‖) volume

#print axioms reflectedGraph_continuous_dot
#print axioms positiveLongCell_reflect_ae_dot
#print axioms positiveLongScale_reflect_ae_dot
#print axioms longScaleReverse_reflect_value_dot
#print axioms longScaleReverse_reflect_row_dot
#print axioms longScaleReverse_reflect_column_dot
end Wigner.PaperOneTrapasso
