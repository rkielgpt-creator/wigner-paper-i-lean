module
public import PaperOneTrapassoActualMidpoint
public import PaperOneTrapassoShortKernelGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Actual smooth midpoint curvature and physical gauge

Trapasso arXiv:2612.40076v1 §§3–4, smooth convex stage. The exact
midpoint quadrature remainder is derived from two polynomial
antiderivatives; the signed absolute bound then follows from the
nonnegative curvature integral. We explicitly use a primitive of
the supplied graph γ. The physical graph has momentum 2πγ, so the
physical phase error is exactly 2π times that remainder. No stopping
partition existence or long-separation bound is asserted.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Real Complex MeasureTheory
open scoped ComplexConjugate Interval

def midpointRemainderDot (F γ : ℝ→ℝ) (x y : ℝ) : ℝ :=
  F x-F y-(x-y)*γ ((x+y)/2)

def leftMidpointPrimitiveDot (F γ γ' : ℝ→ℝ) (y t : ℝ) : ℝ :=
  (t-y)^2/2*γ' t-(t-y)*γ t+F t

def rightMidpointPrimitiveDot (F γ γ' : ℝ→ℝ) (x t : ℝ) : ℝ :=
  (x-t)^2/2*γ' t+(x-t)*γ t+F t

theorem left_midpoint_primitive_deriv_dot (F γ γ' κ : ℝ→ℝ) (y t : ℝ)
    (hF : HasDerivAt F (γ t) t) (hγ : HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' (κ t) t) :
    HasDerivAt (leftMidpointPrimitiveDot F γ γ' y) ((t-y)^2/2*κ t) t := by
  have hD : HasDerivAt (fun a : ℝ=>a-y) 1 t := (hasDerivAt_id' t).sub_const y
  have hQ : HasDerivAt (fun a : ℝ => (a-y)^2/2) (t-y) t := by
    convert (hD.pow 2).div_const 2 using 1; ring
  have h := ((hQ.mul hγ').sub (hD.mul hγ)).add hF
  convert h using 1 <;> first | rfl | ring

theorem right_midpoint_primitive_deriv_dot (F γ γ' κ : ℝ→ℝ) (x t : ℝ)
    (hF : HasDerivAt F (γ t) t) (hγ : HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' (κ t) t) :
    HasDerivAt (rightMidpointPrimitiveDot F γ γ' x) ((x-t)^2/2*κ t) t := by
  have hD : HasDerivAt (fun a : ℝ => x-a) (-1:ℝ) t := by
    exact (hasDerivAt_id' t).const_sub x
  have hQ : HasDerivAt (fun a : ℝ => (x-a)^2/2) (-(x-t)) t := by
    convert (hD.pow 2).div_const 2 using 1; ring
  have h := ((hQ.mul hγ').add (hD.mul hγ)).add hF
  convert h using 1 <;> first | rfl | ring

/-- The exact signed midpoint remainder formula. No estimate and
no midpoint quadrature identity are assumed. -/
theorem midpoint_remainder_formula_dot (F γ γ' κ : ℝ→ℝ) (x y : ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) :
    midpointRemainderDot F γ x y =
      (∫ t in y..(x+y)/2,(t-y)^2/2*κ t)+
      (∫ t in (x+y)/2..x,(x-t)^2/2*κ t) := by
  let m := (x+y)/2
  have hl (t : ℝ) (_ht : t∈uIcc y m) :
      HasDerivAt (leftMidpointPrimitiveDot F γ γ' y) ((t-y)^2/2*κ t) t :=
    left_midpoint_primitive_deriv_dot F γ γ' κ y t (hF t) (hγ t) (hγ' t)
  have hr (t : ℝ) (_ht : t∈uIcc m x) :
      HasDerivAt (rightMidpointPrimitiveDot F γ γ' x) ((x-t)^2/2*κ t) t :=
    right_midpoint_primitive_deriv_dot F γ γ' κ x t (hF t) (hγ t) (hγ' t)
  have hlC : Continuous (fun t : ℝ => (t-y)^2/2*κ t) := by fun_prop
  have hrC : Continuous (fun t : ℝ => (x-t)^2/2*κ t) := by fun_prop
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt hl (hlC.intervalIntegrable y m)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt hr (hrC.intervalIntegrable m x)
  change midpointRemainderDot F γ x y = (∫ t in y..m,(t-y)^2/2*κ t)+
    (∫ t in m..x,(x-t)^2/2*κ t)
  rw [hL,hR]
  unfold midpointRemainderDot leftMidpointPrimitiveDot rightMidpointPrimitiveDot
  dsimp [m]
  ring

theorem midpoint_remainder_swap_dot (F γ : ℝ→ℝ) (x y : ℝ) :
    midpointRemainderDot F γ y x = -midpointRemainderDot F γ x y := by
  unfold midpointRemainderDot
  rw [add_comm y x]
  ring

/-- If x≥y on the actual graph, the positive midpoint error is at
most (x−y)²/8 times the curvature mass on [y,x]. -/
theorem midpoint_remainder_ordered_bound_dot (F γ γ' κ : ℝ→ℝ) {x y : ℝ}
    (hyx : y≤x)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t) :
    0≤midpointRemainderDot F γ x y ∧
    midpointRemainderDot F γ x y ≤ (x-y)^2/8*(∫ t in y..x,κ t) := by
  let m := (x+y)/2
  let C := (x-y)^2/8
  have hym : y≤m := by dsimp [m]; linarith
  have hmx : m≤x := by dsimp [m]; linarith
  have hlC : Continuous (fun t : ℝ => (t-y)^2/2*κ t) := by fun_prop
  have hrC : Continuous (fun t : ℝ => (x-t)^2/2*κ t) := by fun_prop
  have hCC : Continuous (fun t : ℝ => C*κ t) := continuous_const.mul hκ
  have hL : (∫ t in y..m,(t-y)^2/2*κ t)≤C*(∫ t in y..m,κ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hym (hlC.intervalIntegrable y m) (hCC.intervalIntegrable y m)
    intro t ht
    have hs : t-y≤(x-y)/2 := by dsimp [m] at ht; linarith [ht.2]
    have hs0 : 0≤t-y := sub_nonneg.mpr ht.1
    have hq := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) (hκ0 t)
  have hR : (∫ t in m..x,(x-t)^2/2*κ t)≤C*(∫ t in m..x,κ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hmx (hrC.intervalIntegrable m x) (hCC.intervalIntegrable m x)
    intro t ht
    have hs : x-t≤(x-y)/2 := by dsimp [m] at ht; linarith [ht.1]
    have hs0 : 0≤x-t := sub_nonneg.mpr ht.2
    have hq := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) (hκ0 t)
  have hL0 : 0≤∫ t in y..m,(t-y)^2/2*κ t :=
    intervalIntegral.integral_nonneg_of_forall hym
      (fun t => mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hκ0 t))
  have hR0 : 0≤∫ t in m..x,(x-t)^2/2*κ t :=
    intervalIntegral.integral_nonneg_of_forall hmx
      (fun t => mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hκ0 t))
  rw [midpoint_remainder_formula_dot F γ γ' κ x y hF hγ hγ' hκ]
  change 0≤(∫ t in y..m,(t-y)^2/2*κ t)+(∫ t in m..x,(x-t)^2/2*κ t) ∧ _≤_
  refine ⟨add_nonneg hL0 hR0,?_⟩
  calc
    _ ≤ C*(∫ t in y..m,κ t)+C*(∫ t in m..x,κ t) := add_le_add hL hR
    _ = C*((∫ t in y..m,κ t)+(∫ t in m..x,κ t)) := (mul_add ..).symm
    _ = _ := by rw [intervalIntegral.integral_add_adjacent_intervals
      (hκ.intervalIntegrable y m) (hκ.intervalIntegrable m x)]

/-- Unsigned separation and a genuine containing interval. Both
orientations of (x,y), including coincidence, are covered. -/
theorem midpoint_remainder_in_interval_bound_dot (F γ γ' κ : ℝ→ℝ)
    {x y A B : ℝ} (hx : x∈Icc A B) (hy : y∈Icc A B)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t) :
    |midpointRemainderDot F γ x y| ≤ |x-y|^2/8*(∫ t in Icc A B,κ t) := by
  have hMono (a b : ℝ) (hab : a≤b) (ha : a∈Icc A B) (hb : b∈Icc A B) :
      (∫ t in a..b,κ t)≤∫ t in Icc A B,κ t := by
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
    exact Filter.Eventually.of_forall fun t ht => ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩
  rcases le_total y x with hyx|hxy
  · have hh := midpoint_remainder_ordered_bound_dot F γ γ' κ hyx hF hγ hγ' hκ hκ0
    rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hh.2.trans (mul_le_mul_of_nonneg_left (hMono y x hyx hy hx) (by positivity))
  · have hh := midpoint_remainder_ordered_bound_dot F γ γ' κ hxy hF hγ hγ' hκ hκ0
    rw [midpoint_remainder_swap_dot F γ y x,abs_neg,abs_of_nonneg hh.1,
      abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hh.2.trans (mul_le_mul_of_nonneg_left (hMono x y hxy hx hy) (by positivity))

/-- Triple cell and actual physical phase error. -/
def cellTripleDot (a b : ℝ) : Set ℝ := Icc (a-(b-a)) (b+(b-a))
def physicalMidpointPhaseErrorDot (F γ : ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  2*Real.pi*midpointRemainderDot F γ z.1 z.2

/-- The genuine stopping condition on triple-cell curvature implies
the physical phase remainder required in the near-kernel proof.
The bound involves the actual nonnegative κ=γ″; no phase-error
assumption survives beyond that stopping condition. -/
theorem physical_midpoint_phase_curvature_bound_dot (F γ γ' κ : ℝ→ℝ)
    {a b x y : ℝ} (hab : a<b) (hm : (x+y)/2∈Ico a b) (hNear : |x-y|<b-a)
    (hF : ∀ t,HasDerivAt F (γ t) t)
    (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStop : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1) :
    |physicalMidpointPhaseErrorDot F γ (x,y)|≤
      2*Real.pi*|x-y|^2/(8*(b-a)^2) := by
  have hs : 0<b-a := sub_pos.mpr hab
  have hD := short_midpoint_double_support_dot hm hNear
  have hsub : cellDoubleDot a b⊆cellTripleDot a b := by
    intro t ht
    change a-(b-a)≤t ∧ t≤b+(b-a)
    change a-(b-a)/2≤t ∧ t≤b+(b-a)/2 at ht
    constructor <;> linarith [ht.1,ht.2]
  have hR : |midpointRemainderDot F γ x y|≤|x-y|^2/8*(∫ t in cellTripleDot a b,κ t) :=
    midpoint_remainder_in_interval_bound_dot F γ γ' κ
      (hsub hD.1) (hsub hD.2) hF hγ hγ' hκ hκ0
  have hMass : (∫ t in cellTripleDot a b,κ t) ≤ 1/(b-a)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hs)).2
    linarith [hStop, mul_comm ((b-a)^2) (∫ t in cellTripleDot a b,κ t)]
  unfold physicalMidpointPhaseErrorDot
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
  calc
    _ ≤ 2*Real.pi*(|x-y|^2/8*(∫ t in cellTripleDot a b,κ t)) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ 2*Real.pi*(|x-y|^2/8*(1/(b-a)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass (by positivity)) (by positivity)
    _ = _ := by field_simp [hs.ne']

/-- Canonical primitive exists for the actual continuous graph. -/
theorem actual_midpoint_primitive_exists_dot (γ : ℝ→ℝ) (hγ : Continuous γ) :
    ∀ t,HasDerivAt (fun x : ℝ => ∫ a in 0..x,γ a) (γ t) t := by
  intro t
  exact intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 t)
    hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt

#print axioms left_midpoint_primitive_deriv_dot
#print axioms right_midpoint_primitive_deriv_dot
#print axioms midpoint_remainder_formula_dot
#print axioms midpoint_remainder_swap_dot
#print axioms midpoint_remainder_ordered_bound_dot
#print axioms midpoint_remainder_in_interval_bound_dot
#print axioms physical_midpoint_phase_curvature_bound_dot
#print axioms actual_midpoint_primitive_exists_dot
end Wigner.PaperOneTrapasso
