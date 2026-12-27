module
public import PaperOneTrapassoSmoothMidpointCurvature
public import PaperOneTrapassoActualShortError
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual physical midpoint phase gauge and curvature-controlled error

Physical momentum p=2πγ; the exact kernel phase differs from the
primitive difference by the signed midpoint remainder. The same
unit-modulus gauge on both tests preserves each actual L² energy.
This module also discharges the phase-bound premise of the finite
near-cell error theorem from the real stopping curvature condition
on each triple. The remaining issue is existence/completeness of
the actual stopping partition and finite near/long split.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Real Complex MeasureTheory
open scoped ComplexConjugate BigOperators

def midpointGaugeDot (F : ℝ→ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*F x:ℝ):ℂ)*Complex.I)

def midpointGaugedTestDot (F : ℝ→ℝ) (u : ℝ→ℂ) (x : ℝ) : ℂ :=
  conj (midpointGaugeDot F x)*u x

theorem midpointGauge_norm_dot (F : ℝ→ℝ) (x : ℝ) :
    ‖midpointGaugeDot F x‖=1 :=
  Complex.norm_exp_ofReal_mul_I (2*Real.pi*F x)

theorem midpointGauge_conj_dot (F : ℝ→ℝ) (x : ℝ) :
    conj (midpointGaugeDot F x) =
      Complex.exp (((-(2*Real.pi*F x):ℝ):ℂ)*Complex.I) := by
  unfold midpointGaugeDot
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

/-- Exact literal positive-separation graph kernel factorization,
in the actual h=1 physical convention. The total division function
is the same on both sides off the passed cutoff and both sides are
zero on the omitted band. -/
theorem physical_graph_gauge_kernel_dot (F γ : ℝ→ℝ) (ε x y : ℝ) :
    physicalGraphKernelDot (fun m => 2*Real.pi*γ m) ε x y =
      midpointGaugeDot F x*
        (if ε < |x-y| then shortGaugedValueDot (physicalMidpointPhaseErrorDot F γ (x,y)) (x-y) else 0)*
        conj (midpointGaugeDot F y) := by
  unfold physicalGraphKernelDot
  by_cases ht : ε < |x-y|
  · rw [ite_eq_left ht,ite_eq_left ht,midpointGauge_conj_dot,midpointGaugeDot,shortGaugedValueDot]
    let A : ℂ := ((2*Real.pi*F x:ℝ):ℂ)*Complex.I
    let B : ℂ := ((-physicalMidpointPhaseErrorDot F γ (x,y):ℝ):ℂ)*Complex.I
    let C : ℂ := ((-(2*Real.pi*F y):ℝ):ℂ)*Complex.I
    let D : ℂ := (((x-y)*(2*Real.pi*γ ((x+y)/2)):ℝ):ℂ)*Complex.I
    let d : ℂ := 2*(Real.pi:ℂ)*Complex.I*((x-y:ℝ):ℂ)
    have hPhase : A+B+C=D := by
      dsimp [A,B,C,D,physicalMidpointPhaseErrorDot,midpointRemainderDot]
      push_cast
      ring
    change Complex.exp D/d=Complex.exp A*(Complex.exp B/d)*Complex.exp C
    rw [← hPhase,Complex.exp_add,Complex.exp_add]
    ring
  · rw [ite_eq_right ht,ite_eq_right ht,mul_zero,zero_mul]

/-- Conjugation by the same actual gauge on both tests. This is a
pointwise identity in the actual graph product-space integrand. -/
theorem physical_graph_gauge_pair_dot (F γ : ℝ→ℝ) (ε x y : ℝ) (u v : ℝ→ℂ) :
    conj (v x)*physicalGraphKernelDot (fun m => 2*Real.pi*γ m) ε x y*u y =
      conj (midpointGaugedTestDot F v x)*
        (if ε < |x-y| then shortGaugedValueDot (physicalMidpointPhaseErrorDot F γ (x,y)) (x-y) else 0)*
        midpointGaugedTestDot F u y := by
  rw [physical_graph_gauge_kernel_dot F γ ε x y]
  unfold midpointGaugedTestDot
  simp only [map_mul,Complex.conj_conj]
  ring

theorem midpoint_gauged_test_norm_dot (F : ℝ→ℝ) (u : ℝ→ℂ) (x : ℝ) :
    ‖midpointGaugedTestDot F u x‖=‖u x‖ := by
  simp only [midpointGaugedTestDot,norm_mul,Complex.norm_conj,midpointGauge_norm_dot,one_mul]

theorem midpoint_gauged_test_measurable_dot (F : ℝ→ℝ) (hF : Measurable F) (u : ℝ→ℂ)
    (hu : Measurable u) : Measurable (midpointGaugedTestDot F u) := by
  unfold midpointGaugedTestDot midpointGaugeDot
  fun_prop

theorem midpoint_phase_error_measurable_dot (F γ : ℝ→ℝ) (hF : Measurable F)
    (hγ : Measurable γ) : Measurable (physicalMidpointPhaseErrorDot F γ) := by
  unfold physicalMidpointPhaseErrorDot midpointRemainderDot
  fun_prop

/-- The actual finite short-cell discrepancy for the physical gauge,
with no independent phase-bound or kernel measurability premise:
both are proved from the supplied smooth graph and actual stopping
curvature bound. The output and input test energies remain exactly
those before the unit-modulus gauge. -/
theorem actual_physical_short_error_dot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    {ε : ℝ} (hε : 0<ε)
    (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hpos : ∀ i∈s,a i<b i)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)))
    (hRatio : ∀ i∈s, ∀ j∈s, ∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i≤16*(b j-a j))
    (hStop : ∀ i∈s,(b i-a i)^2*(∫ t in cellTripleDot (a i) (b i),κ t)≤1)
    (u v : ℝ→ℂ) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun y => ‖u y‖^2)) (hvI : Integrable (fun x => ‖v x‖^2)) :
    ‖∑ j∈s,schurPairDot volume volume
      (shortCellErrorValueDot s a b j ε (physicalMidpointPhaseErrorDot F γ))
      (midpointGaugedTestDot F u) (midpointGaugedTestDot F v)‖ ≤
      600*(Real.sqrt ((48:ℝ)*(∫ x,‖v x‖^2))*
        Real.sqrt ((48:ℝ)*(∫ y,‖u y‖^2))) := by
  have hFM : Measurable F := (continuous_iff_continuousAt.2 fun t => (hF t).continuousAt).measurable
  have hγM : Measurable γ := (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt).measurable
  let U := midpointGaugedTestDot F u
  let V := midpointGaugedTestDot F v
  let δ := physicalMidpointPhaseErrorDot F γ
  have hUI : Integrable (fun y => ‖U y‖^2) := by
    simpa only [U,midpoint_gauged_test_norm_dot] using huI
  have hVI : Integrable (fun x => ‖V x‖^2) := by
    simpa only [V,midpoint_gauged_test_norm_dot] using hvI
  have hδ (j : ι) (hj : j∈s) (z : ℝ×ℝ) (hm : (z.1+z.2)/2∈Ico (a j) (b j))
      (hn : |z.1-z.2|<b j-a j) :
      |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2) :=
    physical_midpoint_phase_curvature_bound_dot F γ γ' κ (hpos j hj) hm hn
      hF hγ hγ' hκ hκ0 (hStop j hj)
  have h := short_finite_error_pair_bound_dot s a b hε δ hpos hdis hRatio hδ
    (midpoint_phase_error_measurable_dot F γ hFM hγM) U V
    (midpoint_gauged_test_measurable_dot F hFM u hu)
    (midpoint_gauged_test_measurable_dot F hFM v hv) hUI hVI
  simpa only [U,V,δ,midpoint_gauged_test_norm_dot] using h

#print axioms midpointGauge_norm_dot
#print axioms midpointGauge_conj_dot
#print axioms physical_graph_gauge_kernel_dot
#print axioms physical_graph_gauge_pair_dot
#print axioms midpoint_gauged_test_norm_dot
#print axioms midpoint_gauged_test_measurable_dot
#print axioms midpoint_phase_error_measurable_dot
#print axioms actual_physical_short_error_dot
end Wigner.PaperOneTrapasso
