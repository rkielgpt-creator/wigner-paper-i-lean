module
public import PaperOneTrapassoSmoothMidpointCurvature
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Actual dyadic parent mass and adjacent stopping-cell scales

Trapasso arXiv:2612.40076v1 Lemma 4.2(1),(2), smooth curvature
density. The parent interval at doubled dyadic length is constructed
using true integer division of the grid index. Its triple is inside
the actual nonuple of the child. Violation by the parent implies the
nonuple mass lower bound, hence intersecting doubles have strict
16-comparable lengths. The stopping cell existence and maximality
remain distinct from these consequences of the literal stop rule.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory

def cellNonupleDot (a b : ℝ) : Set ℝ :=
  Icc (a-4*(b-a)) (b+4*(b-a))

def dyadicLeftAtScaleDot (j : ℤ) (s : ℝ) : ℝ := (j:ℝ)*s

def dyadicRightAtScaleDot (j : ℤ) (s : ℝ) : ℝ := ((j+1:ℤ):ℝ)*s

/-- Exact literal interval length at any positive dyadic scale s. -/
theorem dyadic_cell_length_dot (j : ℤ) (s : ℝ) :
    dyadicRightAtScaleDot j s-dyadicLeftAtScaleDot j s=s := by
  unfold dyadicRightAtScaleDot dyadicLeftAtScaleDot
  push_cast
  ring

/-- Genuine integer-division parent endpoints enclose the child,
including negative grid indices. -/
theorem dyadic_actual_parent_contains_dot (j : ℤ) {s : ℝ} (hs : 0<s) :
    dyadicLeftAtScaleDot (j/2) (2*s)≤dyadicLeftAtScaleDot j s ∧
      dyadicRightAtScaleDot j s≤dyadicRightAtScaleDot (j/2) (2*s) := by
  have hEq : ((j%2:ℤ):ℝ)+2*((j/2:ℤ):ℝ)=(j:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv j 2
  have hr0 : (0:ℝ)≤((j%2:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg j (by norm_num : (2:ℤ)≠0)
  have hr1Z : j%2≤1 := by have h := Int.emod_lt_of_pos j (by norm_num : (0:ℤ)<2); omega
  have hr1 : ((j%2:ℤ):ℝ)≤1 := by exact_mod_cast hr1Z
  unfold dyadicLeftAtScaleDot dyadicRightAtScaleDot
  push_cast
  constructor <;> nlinarith [mul_nonneg hr0 hs.le,mul_nonneg (sub_nonneg.mpr hr1) hs.le]

/-- Triple of an actual length-2s containing parent lies in nine
times the child. Only exact endpoint order and length are used. -/
theorem cell_parent_triple_subset_nonuple_dot {a b p q : ℝ}
    (hab : a<b) (hpa : p≤a) (hbq : b≤q) (hLen : q-p=2*(b-a)) :
    cellTripleDot p q⊆cellNonupleDot a b := by
  intro x hx
  change p-(q-p)≤x ∧ x≤q+(q-p) at hx
  change a-4*(b-a)≤x ∧ x≤b+4*(b-a)
  constructor <;> linarith [hx.1,hx.2]

/-- Parent violation implies nonuple curvature lower mass directly,
with the exact factor four. -/
theorem cell_parent_bad_curvature_dot {a b p q : ℝ}
    (hab : a<b) (hpa : p≤a) (hbq : b≤q) (hLen : q-p=2*(b-a))
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : 1<(q-p)^2*(∫ x in cellTripleDot p q,κ x)) :
    1<4*(b-a)^2*(∫ x in cellNonupleDot a b,κ x) := by
  have hsub := cell_parent_triple_subset_nonuple_dot hab hpa hbq hLen
  have hM : (∫ x in cellTripleDot p q,κ x)≤∫ x in cellNonupleDot a b,κ x :=
    setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
      (Filter.Eventually.of_forall hsub)
  calc
    1 < (q-p)^2*(∫ x in cellTripleDot p q,κ x) := hBad
    _ ≤ (q-p)^2*(∫ x in cellNonupleDot a b,κ x) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = _ := by rw [hLen]; ring

/-- Literal stopped dyadic cell's nonuple lower mass, deriving the
parent geometry from its integer index and doubled scale. -/
theorem dyadic_stop_parent_mass_dot (j : ℤ) {s : ℝ} (hs : 0<s)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : 1<(2*s)^2*(∫ x in cellTripleDot
      (dyadicLeftAtScaleDot (j/2) (2*s)) (dyadicRightAtScaleDot (j/2) (2*s)),κ x)) :
    1<4*s^2*(∫ x in cellNonupleDot (dyadicLeftAtScaleDot j s)
      (dyadicRightAtScaleDot j s),κ x) := by
  have hC := dyadic_actual_parent_contains_dot j hs
  have hLen := dyadic_cell_length_dot j s
  have hpLen := dyadic_cell_length_dot (j/2) (2*s)
  have hab : dyadicLeftAtScaleDot j s<dyadicRightAtScaleDot j s := by linarith
  have hh := cell_parent_bad_curvature_dot hab hC.1 hC.2
    (by rw [hpLen,hLen]) κ hκ hκ0 (by simpa only [hpLen] using hBad)
  simpa only [hLen] using hh

/-- Intersecting doubles of two cells with a disparity at least 16
force the smaller cell's nonuple into the larger cell's triple. -/
theorem small_nonuple_inside_large_triple_dot {a b c d x : ℝ}
    (_hab : a<b) (hcd : c<d)
    (hx : x∈cellDoubleDot a b) (hx' : x∈cellDoubleDot c d)
    (hSmall : d-c≤(b-a)/16) :
    cellNonupleDot c d⊆cellTripleDot a b := by
  change a-(b-a)/2≤x ∧ x≤b+(b-a)/2 at hx
  change c-(d-c)/2≤x ∧ x≤d+(d-c)/2 at hx'
  intro t ht
  change c-4*(d-c)≤t ∧ t≤d+4*(d-c) at ht
  change a-(b-a)≤t ∧ t≤b+(b-a)
  constructor <;> linarith [hx.1,hx.2,hx'.1,hx'.2,ht.1,ht.2]

/-- Exact strict adjacent-scale comparison in one direction.
The nonuple lower and triple upper bounds are respectively the
actual parent violation and stop rule. -/
theorem cell_stop_comparable_one_dot {a b c d x : ℝ}
    (hab : a<b) (hcd : c<d) (hx : x∈cellDoubleDot a b) (hx' : x∈cellDoubleDot c d)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hGood : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1)
    (hBad : 1<4*(d-c)^2*(∫ t in cellNonupleDot c d,κ t)) :
    (b-a)/16<d-c := by
  by_contra h
  have ht : d-c≤(b-a)/16 := le_of_not_gt h
  have hsub := small_nonuple_inside_large_triple_dot hab hcd hx hx' ht
  have hM : (∫ t in cellNonupleDot c d,κ t)≤∫ t in cellTripleDot a b,κ t :=
    setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
      (Filter.Eventually.of_forall hsub)
  have hM0 : 0≤∫ t in cellTripleDot a b,κ t := integral_nonneg hκ0
  have hs : 0<b-a := sub_pos.mpr hab
  have ht0 : 0<d-c := sub_pos.mpr hcd
  have hSq : 4*(d-c)^2≤(b-a)^2 := by
    have hq : 2*(d-c)≤b-a := by linarith
    have hh := pow_le_pow_left₀ (show 0≤2*(d-c) by positivity) hq 2
    nlinarith
  have hFalse : (1:ℝ)<1 := calc
    1 < 4*(d-c)^2*(∫ t in cellNonupleDot c d,κ t) := hBad
    _ ≤ 4*(d-c)^2*(∫ t in cellTripleDot a b,κ t) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (b-a)^2*(∫ t in cellTripleDot a b,κ t) := mul_le_mul_of_nonneg_right hSq hM0
    _ ≤ 1 := hGood
  exact (lt_irrefl _ hFalse).elim

/-- Both strict scale comparisons, the literal Lemma 4.2(2). -/
theorem cell_stop_comparable_dot {a b c d x : ℝ}
    (hab : a<b) (hcd : c<d) (hx : x∈cellDoubleDot a b) (hx' : x∈cellDoubleDot c d)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hGoodI : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1)
    (hGoodJ : (d-c)^2*(∫ t in cellTripleDot c d,κ t)≤1)
    (hBadI : 1<4*(b-a)^2*(∫ t in cellNonupleDot a b,κ t))
    (hBadJ : 1<4*(d-c)^2*(∫ t in cellNonupleDot c d,κ t)) :
    (b-a)/16<d-c ∧ d-c<16*(b-a) :=
  ⟨cell_stop_comparable_one_dot hab hcd hx hx' κ hκ hκ0 hGoodI hBadJ,
    by linarith [cell_stop_comparable_one_dot hcd hab hx' hx κ hκ hκ0 hGoodJ hBadI]⟩

#print axioms dyadic_cell_length_dot
#print axioms dyadic_actual_parent_contains_dot
#print axioms cell_parent_triple_subset_nonuple_dot
#print axioms cell_parent_bad_curvature_dot
#print axioms dyadic_stop_parent_mass_dot
#print axioms small_nonuple_inside_large_triple_dot
#print axioms cell_stop_comparable_one_dot
#print axioms cell_stop_comparable_dot
end Wigner.PaperOneTrapasso
