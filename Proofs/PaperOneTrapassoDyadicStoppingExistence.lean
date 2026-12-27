module
public import PaperOneTrapassoDyadicGridStopping
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Existence of genuine stopped dyadic cells on each compact interval

For a continuous nonnegative curvature density, all sufficiently
small dyadic containing cells of a fixed compact interval are
good, by a uniform compact upper bound and the actual triple
length. Nonzero curvature supplies a compact positive mass
interval; all sufficiently large containing triples of the same
compact set contain it, forcing failure of the stop test.
The greatest good integer scale exists and its actual parent
is bad. The affine zero-curvature case is kept separate.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped ENNReal

/-- A containing cell's triple contains the full radius-s interval
centered at x and is contained in radius 2s. -/
theorem gridCell_triple_inner_outer_dot (k j : ℤ) (x : ℝ) (hx : x∈gridCellDot k j) :
    Icc (x-(2:ℝ)^k) (x+(2:ℝ)^k)⊆cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j) ∧
      cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j)⊆
        Icc (x-2*((2:ℝ)^k)) (x+2*((2:ℝ)^k)) := by
  let a := gridCellLeftDot k j
  let b := gridCellRightDot k j
  let s := (2:ℝ)^k
  have hLen : b-a=s := gridCell_length_dot k j
  change a≤x ∧ x<b at hx
  constructor
  · intro q hq
    change a-(b-a)≤q ∧ q≤b+(b-a)
    exact ⟨by linarith [hq.1,hx.1,hLen],by linarith [hq.2,hx.2,hLen]⟩
  · intro q hq
    change a-(b-a)≤q ∧ q≤b+(b-a) at hq
    exact ⟨by linarith [hq.1,hx.2,hLen],by linarith [hq.2,hx.1,hLen]⟩

theorem gridCell_triple_length_dot (k j : ℤ) :
    (volume : Measure ℝ).real (cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j))=
      3*((2:ℝ)^k) := by
  have hab := gridCell_left_lt_right_dot k j
  unfold cellTripleDot
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith [gridCell_length_dot k j]

/-- Positive curvature at one point yields strictly positive
curvature integral on a genuine bounded interval. -/
theorem curvature_positive_interval_dot (κ : ℝ→ℝ) (hκ : Continuous κ)
    (hPos : ∃ x,0<κ x) :
    ∃ p q : ℝ,p<q ∧ 0<(∫ y in Icc p q,κ y) := by
  obtain ⟨u,hu⟩ := hPos
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp (hκ.continuousAt (x:=u))
    (κ u/2) (by positivity)
  let p := u-δ/2
  let q := u+δ/2
  have hpq : p<q := by dsimp [p,q]; linarith
  have hPoint (y : ℝ) (hy : y∈Icc p q) : κ u/2≤κ y := by
    change u-δ/2≤y ∧ y≤u+δ/2 at hy
    have hdist : dist y u<δ := by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have h := hNear hdist
    rw [Real.dist_eq,abs_lt] at h
    linarith [h.1]
  have hConst : IntegrableOn (fun _ : ℝ=>κ u/2) (Icc p q) volume :=
    integrableOn_const (ne_of_lt measure_Icc_lt_top)
  have hM := setIntegral_mono_on hConst hκ.integrableOn_Icc measurableSet_Icc hPoint
  have hInt : (∫ _y in Icc p q,κ u/2)=(q-p)*(κ u/2) := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hpq.le]
  refine ⟨p,q,hpq,?_⟩
  exact (show 0<(q-p)*(κ u/2) from mul_pos (sub_pos.mpr hpq) (by positivity)).trans_le
    (hInt ▸ hM)

/-- Uniform small-cell goodness on a compact interval, by the
true compact curvature upper bound, not a supplied scale cutoff. -/
theorem gridCell_uniform_small_good_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    {A B : ℝ} (hAB : A≤B) :
    ∃ L : ℤ,∀ k≤L,∀ x∈Icc A B,gridCellGoodDot κ k (gridCellIndexDot k x) := by
  obtain ⟨u,_hu,hMax⟩ := (isCompact_Icc : IsCompact (Icc (A-2) (B+2))).exists_isMaxOn
    ⟨A,⟨by linarith,by linarith⟩⟩ hκ.continuousOn
  let C := κ u
  have hC : 0≤C := hκ0 u
  have hBound (q : ℝ) (hq : q∈Icc (A-2) (B+2)) : κ q≤C := hMax hq
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3*(C+1)) (show (1:ℝ)<2 by norm_num)
  let L : ℤ := -(n:ℤ)
  have hL : (2:ℝ)^L<1/(3*(C+1)) := by
    dsimp [L]
    rw [zpow_neg,zpow_natCast,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hn
  refine ⟨L,?_⟩
  intro k hk x hx
  let s := (2:ℝ)^k
  let j := gridCellIndexDot k x
  let D := cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j)
  have hs : 0<s := by dsimp [s]; positivity
  have hsδ : s≤1/(3*(C+1)) := (zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) hk).trans hL.le
  have hs1 : s≤1 := hsδ.trans ((div_le_one (by positivity)).2 (by linarith))
  have hOuter := (gridCell_triple_inner_outer_dot k j x (gridCell_contains_dot k x)).2
  have hCap (y : ℝ) (hy : y∈D) : κ y≤C := by
    have hh := hOuter hy
    exact hBound y ⟨by linarith [hh.1,hx.1],by linarith [hh.2,hx.2]⟩
  have hFin : (volume : Measure ℝ) D≠∞ := ne_of_lt measure_Icc_lt_top
  have hMass : (∫ y in D,κ y)≤(∫ _y in D,C) :=
    setIntegral_mono_on hκ.integrableOn_Icc (integrableOn_const hFin)
      measurableSet_Icc hCap
  rw [setIntegral_const,smul_eq_mul,show volume.real D=3*s from gridCell_triple_length_dot k j] at hMass
  have hMass0 : 0≤∫ y in D,κ y := integral_nonneg hκ0
  have hSq : s^2≤1 := by
    calc
      _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ hs.le hs1 2
      _ = 1 := by norm_num
  have hSc := (le_div_iff₀ (show 0<3*(C+1) by positivity)).mp hsδ
  change s^2*(∫ q in D,κ q)≤1
  calc
    _ ≤ 1*(∫ q in D,κ q) := mul_le_mul_of_nonneg_right hSq hMass0
    _ ≤ 3*s*C := by linarith [hMass]
    _ ≤ _ := by nlinarith [hSc,hs.le]

/-- Uniform large-cell failure on a compact interval from a
genuine positive curvature mass interval, not global compact
support or an assumed large-scale stopping law. -/
theorem gridCell_uniform_large_bad_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hPos : ∃ x,0<κ x) {A B : ℝ} (_hAB : A≤B) :
    ∃ U : ℤ,∀ k≥U,∀ x∈Icc A B,¬gridCellGoodDot κ k (gridCellIndexDot k x) := by
  obtain ⟨p,q,_hpq,hm⟩ := curvature_positive_interval_dot κ hκ hPos
  let m := ∫ y in Icc p q,κ y
  let H := 1+|A|+|B|+|p|+|q|+1/m
  have hm0 : 0<m := hm
  have hInv : 0<1/m := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt H (show (1:ℝ)<2 by norm_num)
  let U : ℤ := n
  have hU : H<(2:ℝ)^U := by
    change H<(2:ℝ)^(n:ℤ)
    rw [zpow_natCast]
    exact hn
  refine ⟨U,?_⟩
  intro k hk x hx hGood
  let s := (2:ℝ)^k
  let D := cellTripleDot (gridCellLeftDot k (gridCellIndexDot k x))
    (gridCellRightDot k (gridCellIndexDot k x))
  have hsH : H<s := hU.trans_le (zpow_le_zpow_right₀ (show (1:ℝ)≤2 by norm_num) hk)
  have hIn : Icc p q⊆Icc (x-s) (x+s) := by
    intro y hy
    have hAx := neg_abs_le A
    have hBx := le_abs_self B
    have hpy := neg_abs_le p
    have hqy := le_abs_self q
    have hs' : 1+|A|+|B|+|p|+|q|+1/m<s := hsH
    exact ⟨by linarith [hx.1,hx.2,hy.1,hy.2,hAx,hBx,hpy,hqy,hs',hInv,
      abs_nonneg A,abs_nonneg B,abs_nonneg p,abs_nonneg q],
      by linarith [hx.1,hx.2,hy.1,hy.2,hAx,hBx,hpy,hqy,hs',hInv,
      abs_nonneg A,abs_nonneg B,abs_nonneg p,abs_nonneg q]⟩
  have hTriple := (gridCell_triple_inner_outer_dot k (gridCellIndexDot k x) x (gridCell_contains_dot k x)).1
  have hmD : m≤∫ y in D,κ y :=
    setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
      (Filter.Eventually.of_forall (hIn.trans hTriple))
  have hs1 : 1<s := by dsimp [H] at hsH; linarith [hInv,abs_nonneg A,abs_nonneg B,abs_nonneg p,abs_nonneg q]
  have hsInv : 1/m<s := by dsimp [H] at hsH; linarith [abs_nonneg A,abs_nonneg B,abs_nonneg p,abs_nonneg q]
  have hsm : 1<s*m := (div_lt_iff₀ hm0).mp hsInv
  have hS2 : s≤s^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (show 0≤s by linarith)]
  have hBad : 1<s^2*(∫ y in D,κ y) :=
    hsm.trans_le (mul_le_mul hS2 hmD hm0.le (sq_nonneg s))
  exact (not_le_of_gt hBad) hGood

/-- The actual maximal good integer scale for a point in the
compact interval is a stopped cell, because its genuine parent
has the next integer scale. -/
theorem gridCell_stopped_exists_between_dot (κ : ℝ→ℝ) {A B : ℝ} {L U : ℤ}
    (hSmall : ∀ k≤L,∀ x∈Icc A B,gridCellGoodDot κ k (gridCellIndexDot k x))
    (hLarge : ∀ k≥U,∀ x∈Icc A B,¬gridCellGoodDot κ k (gridCellIndexDot k x))
    {x : ℝ} (hx : x∈Icc A B) :
    ∃ k : ℤ,L≤k ∧ k<U ∧ gridCellStoppedDot κ k (gridCellIndexDot k x) := by
  let P : ℤ→Prop := fun k=>gridCellGoodDot κ k (gridCellIndexDot k x)
  have hL : P L := hSmall L le_rfl x hx
  have hBdd : ∃ b : ℤ,∀ k : ℤ,P k→k≤b := ⟨U,fun k hk=>by
    by_contra h
    exact hLarge k (le_of_lt (lt_of_not_ge h)) x hx hk⟩
  obtain ⟨k,hk,hMax⟩ := Int.exists_greatest_of_bdd hBdd ⟨L,hL⟩
  refine ⟨k,hMax L hL,lt_of_not_ge (fun h=>hLarge k h x hx hk),hk,?_⟩
  intro hp
  have hp' : P (k+1) := by
    change gridCellGoodDot κ (k+1) (gridCellIndexDot (k+1) x)
    rw [gridCellIndex_parent_dot]
    exact hp
  have hh := hMax (k+1) hp'
  omega

#print axioms gridCell_triple_inner_outer_dot
#print axioms gridCell_triple_length_dot
#print axioms curvature_positive_interval_dot
#print axioms gridCell_uniform_small_good_dot
#print axioms gridCell_uniform_large_bad_dot
#print axioms gridCell_stopped_exists_between_dot
end Wigner.PaperOneTrapasso
