module
public import PaperOneTrapassoLongReflectStopping

@[expose] public section

/-!
# Actual positive and reverse cross-scale operator norm decay

The nonoscillatory column bound follows from the actual band row
and column cap of both finite scale sums. The actual oscillatory
row bounds, including the reflected reverse product, now feed
the true represented-operator Schur theorem. Both T_s T_t* and
T_s* T_t therefore have norm at most 312/(Ns/t)^(1/8), with all
stopping data as explicit literal hypotheses.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory ContinuousLinearMap

def eighthRootDot (x : ℝ) : ℝ := Real.sqrt (fourthRootDot x)

theorem eighthRoot_nonneg_dot (x : ℝ) : 0≤eighthRootDot x := Real.sqrt_nonneg _

theorem eighthRoot_pos_dot {x : ℝ} (hx : 0<x) : 0<eighthRootDot x := by
  unfold eighthRootDot fourthRootDot
  positivity

def positiveLongScaleOperatorDot {ι : Type*} (S : Finset ι) (γ : ℝ→ℝ)
    (hγ : Continuous γ) (a : ι→ℝ) (s N ε : ℝ) (hs : 0<s) (hN : 0<N) :
    PhysicalKernelL2Dot→L[ℂ]PhysicalKernelL2Dot :=
  finiteKernelOperatorDot
    (positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) (N*s) ε (mul_pos hN hs))

theorem longScaleCross_operator_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    finiteKernelOperatorDot (longScaleCrossDataDot S T γ hγ a c s t N ε hs ht hN)=
    (positiveLongScaleOperatorDot S γ hγ a s N ε hs hN).comp
      (positiveLongScaleOperatorDot T γ hγ c t N ε ht hN).adjoint := by
  unfold longScaleCrossDataDot positiveLongScaleOperatorDot
  rw [finiteKernelOperator_composition_dot,finiteKernelOperator_adjoint_dot]

theorem longScaleReverse_operator_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    finiteKernelOperatorDot (longScaleReverseDataDot S T γ hγ a c s t N ε hs ht hN)=
      (positiveLongScaleOperatorDot S γ hγ a s N ε hs hN).adjoint.comp
      (positiveLongScaleOperatorDot T γ hγ c t N ε ht hN) := by
  unfold longScaleReverseDataDot positiveLongScaleOperatorDot
  rw [finiteKernelOperator_composition_dot,finiteKernelOperator_adjoint_dot]

theorem positiveLongScale_rowColumn_le_one_dot {ι : Type*} (S : Finset ι)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (s R ε : ℝ) (hR : 0<R)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s))) :
    (∀ x,(∫ y,‖(positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) R ε hR).K (x,y)‖)≤1) ∧
    (∀ y,(∫ x,‖(positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) R ε hR).K (x,y)‖)≤1) := by
  have h := positiveLongScale_rowColumn_dot S γ hγ a (fun i=>a i+s) R ε hR hD
  have hπ : 1/(2*Real.pi)≤1 := (div_le_one (by positivity)).2 (by linarith [Real.two_le_pi])
  exact ⟨fun x=>(h.1 x).trans hπ,fun y=>(h.2 y).trans hπ⟩

/-- The literal composition has uniform column cap, as does its
positive/reverse counterpart. This is not an assumed bound on
the oscillatory absolute kernel. -/
theorem longScaleCrossReverse_column_le_one_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N)
    (hDS : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s)))
    (hDT : (↑T : Set κ).PairwiseDisjoint (fun j=>Ico (c j) (c j+t))) :
    (∀ z,(∫ x,‖(longScaleCrossDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)‖)≤1) ∧
    (∀ z,(∫ x,‖(longScaleReverseDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)‖)≤1) := by
  let D := positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) (N*s) ε (mul_pos hN hs)
  let E := positiveLongScaleDataDot T γ hγ c (fun j=>c j+t) (N*t) ε (mul_pos hN ht)
  have hD := positiveLongScale_rowColumn_le_one_dot S γ hγ a s (N*s) ε (mul_pos hN hs) hDS
  have hE := positiveLongScale_rowColumn_le_one_dot T γ hγ c t (N*t) ε (mul_pos hN ht) hDT
  have hAdj (F : FiniteRectKernelDot)
      (hRow : ∀ x,(∫ y,‖F.K (x,y)‖)≤1)
      (hCol : ∀ y,(∫ x,‖F.K (x,y)‖)≤1) :
      (∀ x,(∫ y,‖(finiteKernelAdjointDataDot F).K (x,y)‖)≤1) ∧
      (∀ y,(∫ x,‖(finiteKernelAdjointDataDot F).K (x,y)‖)≤1) := by
    constructor
    · intro x
      simpa only [finiteKernelAdjointDataDot,Prod.swap,Complex.norm_conj] using hCol x
    · intro y
      simpa only [finiteKernelAdjointDataDot,Prod.swap,Complex.norm_conj] using hRow y
  have hDA := hAdj D hD.1 hD.2
  have hEA := hAdj E hE.1 hE.2
  have hCross := finiteKernelComposition_rowColumn_bound_dot D (finiteKernelAdjointDataDot E)
    (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1) hD.1 hD.2 hEA.1 hEA.2
  have hRev := finiteKernelComposition_rowColumn_bound_dot (finiteKernelAdjointDataDot D) E
    (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤1) hDA.1 hDA.2 hE.1 hE.2
  exact ⟨fun z=>by simpa only [one_mul] using! hCross.2 z,
    fun z=>by simpa only [one_mul] using! hRev.2 z⟩

theorem longScale_schur_norm_dot (D : FiniteRectKernelDot) {q : ℝ} (hq : 0<q)
    (hRow : ∀ x,(∫ y,‖D.K (x,y)‖)≤97200/fourthRootDot q)
    (hCol : ∀ y,(∫ x,‖D.K (x,y)‖)≤1) :
    ‖finiteKernelOperatorDot D‖≤312/eighthRootDot q := by
  have hF : 0<fourthRootDot q := by unfold fourthRootDot; positivity
  have hE := eighthRoot_pos_dot hq
  have hB : (0:ℝ)≤97200/fourthRootDot q := by positivity
  have h := finiteKernelOperator_norm_dot D hB (show (0:ℝ)≤1 by norm_num) hRow hCol
  have hS : Real.sqrt (97200/fourthRootDot q)≤312/eighthRootDot q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,show (eighthRootDot q)^2=fourthRootDot q from Real.sq_sqrt hF.le]
    exact div_le_div_of_nonneg_right (by norm_num) hF.le
  exact (by simpa only [Real.sqrt_one,mul_one] using h : ‖finiteKernelOperatorDot D‖≤
    Real.sqrt (97200/fourthRootDot q)).trans hS

/-- Simultaneous actual positive and reverse product operator norm
estimates with explicit decay on the two true scale sums. -/
theorem longScale_pair_operator_bound_dot {ι κι : Type*} (S : Finset ι) (T : Finset κι)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) (a : ι→ℝ) (c : κι→ℝ)
    {s t N ε : ℝ} (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 1≤N) (hε : 0<ε)
    (hDS : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s)))
    (hDT : (↑T : Set κι).PairwiseDisjoint (fun j=>Ico (c j) (c j+t)))
    (hOrder : ∀ i∈S,∀ j∈T,a i+s≤c j ∨ c j+t≤a i ∨ (a i=c j ∧ a i+s=c j+t))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStopS : ∀ i∈S,s^2*(∫ q in cellTripleDot (a i) (a i+s),κ q)≤1)
    (hStopT : ∀ j∈T,t^2*(∫ q in cellTripleDot (c j) (c j+t),κ q)≤1)
    (hBadT : ∀ j∈T,1<4*t^2*(∫ q in cellNonupleDot (c j) (c j+t),κ q)) :
    ‖(positiveLongScaleOperatorDot S γ hGamma a s N ε hs (by linarith)).comp
       (positiveLongScaleOperatorDot T γ hGamma c t N ε ht (by linarith)).adjoint‖≤
      312/eighthRootDot (N*(s/t)) ∧
    ‖(positiveLongScaleOperatorDot S γ hGamma a s N ε hs (by linarith)).adjoint.comp
       (positiveLongScaleOperatorDot T γ hGamma c t N ε ht (by linarith))‖≤
      312/eighthRootDot (N*(s/t)) := by
  have hN0 : 0<N := by linarith
  have hCol := longScaleCrossReverse_column_le_one_dot S T γ hGamma a c s t N ε hs ht hN0 hDS hDT
  have hCross := longScale_schur_norm_dot
    (longScaleCrossDataDot S T γ hGamma a c s t N ε hs ht hN0)
    (show 0<N*(s/t) by positivity)
    (fun x=>longScaleCross_oscillatory_row_dot S T γ γ' κ hGamma a c x
      hs ht hts hN hε hDS hDT hOrder hγ hγ' hκ hκ0 hStopS hStopT hBadT) hCol.1
  have hRev := longScale_schur_norm_dot
    (longScaleReverseDataDot S T γ hGamma a c s t N ε hs ht hN0)
    (show 0<N*(s/t) by positivity)
    (fun x=>longScaleReverse_oscillatory_row_dot S T γ γ' κ hGamma a c x
      hs ht hts hN hε hDS hDT hOrder hγ hγ' hκ hκ0 hStopS hStopT hBadT) hCol.2
  rw [longScaleCross_operator_dot] at hCross
  rw [longScaleReverse_operator_dot] at hRev
  exact ⟨hCross,hRev⟩

#print axioms eighthRoot_nonneg_dot
#print axioms eighthRoot_pos_dot
#print axioms longScaleCross_operator_dot
#print axioms longScaleReverse_operator_dot
#print axioms positiveLongScale_rowColumn_le_one_dot
#print axioms longScaleCrossReverse_column_le_one_dot
#print axioms longScale_schur_norm_dot
#print axioms longScale_pair_operator_bound_dot
end Wigner.PaperOneTrapasso
