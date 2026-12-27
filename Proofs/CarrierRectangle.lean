module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Mixed derivatives and strict four-corner inequalities

OUR-ADAPTATION of Ryan Kielhorn's Wigner team argument in Paper I,
`unbounded.tex`, lines 351–371 (ub:amplify). The two variables are the
real curve parameters. Only the mixed derivative needs joint continuity.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Filter Topology

variable {D G H : ℝ → ℝ → ℝ} {a b c d : ℝ}

private theorem carrier_inner_integrable (hcd : c ≤ d)
    (hc : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d)) {x : ℝ} (hx : x ∈ Icc a b) :
    IntervalIntegrable (H x) volume c d := by
  apply ContinuousOn.intervalIntegrable_of_Icc hcd
  exact hc.comp' (f := fun y : ℝ => (x, y))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)

private theorem carrier_outer_integrable (hab : a ≤ b) (hcd : c ≤ d)
    (hc : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => ∫ y in c..d, H x y) volume a b := by
  have hi : IntegrableOn H.uncurry (Ioc a b ×ˢ Ioc c d) :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact hi.integral_prod_left

/-- The cost of the increasing matching minus that of the crossed matching.
The inner integral gives the difference of first derivatives. Its integrability
in the outer variable follows from continuity of the mixed derivative alone. -/
theorem carrier_rectangle_integral (hab : a ≤ b) (hcd : c ≤ d)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun t => D t y) (G x y) x ∧ HasDerivAt (G x) (H x y) y)
    (hc : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d)) :
    D a c + D b d - (D a d + D b c) = ∫ x in a..b, ∫ y in c..d, H x y := by
  have hdiff (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t => D t d - D t c) (∫ y in c..d, H x y) x := by
    rw [uIcc_of_le hab] at hx
    have hinner (y : ℝ) (hy : y ∈ uIcc c d) : HasDerivAt (G x) (H x y) y := by
      rw [uIcc_of_le hcd] at hy
      exact (hd x hx y hy).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hinner (carrier_inner_integrable hcd hc hx)]
    exact (hd x hx d (right_mem_Icc.mpr hcd)).1.sub (hd x hx c (left_mem_Icc.mpr hcd)).1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (carrier_outer_integrable hab hcd hc)]
  ring

/-- A positive mixed derivative favors the increasing matching. -/
theorem carrier_rectangle_pos (hab : a < b) (hcd : c < d)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun t => D t y) (G x y) x ∧ HasDerivAt (G x) (H x y) y)
    (hc : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d))
    (hp : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, 0 < H x y) :
    D a d + D b c < D a c + D b d := by
  rw [← sub_pos, carrier_rectangle_integral hab.le hcd.le hd hc]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (carrier_outer_integrable hab.le hcd.le hc) ?_ hab
  intro x hx
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (carrier_inner_integrable hcd.le hc (Ioo_subset_Icc_self hx)) (hp x hx) hcd

/-- A negative mixed derivative favors the crossed matching. -/
theorem carrier_rectangle_neg (hab : a < b) (hcd : c < d)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      HasDerivAt (fun t => D t y) (G x y) x ∧ HasDerivAt (G x) (H x y) y)
    (hc : ContinuousOn H.uncurry (Icc a b ×ˢ Icc c d))
    (hn : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, H x y < 0) :
    D a c + D b d < D a d + D b c := by
  have h := carrier_rectangle_pos (D := -D) (G := -G) (H := -H) hab hcd
    (fun x hx y hy => ⟨(hd x hx y hy).1.neg, (hd x hx y hy).2.neg⟩)
    hc.neg (fun x hx y hy => neg_pos.mpr (hn x hx y hy))
  simp only [Pi.neg_apply] at h
  linarith only [h]

/-- One orientation works for every rectangle in the two parameter intervals. -/
def CarrierRectangleSign (D : ℝ → ℝ → ℝ) (U V : Set ℝ) : Prop :=
  (∀ ⦃a b c d : ℝ⦄, a ∈ U → b ∈ U → c ∈ V → d ∈ V → a < b → c < d →
    D a d + D b c < D a c + D b d) ∨
  (∀ ⦃a b c d : ℝ⦄, a ∈ U → b ∈ U → c ∈ V → d ∈ V → a < b → c < d →
    D a c + D b d < D a d + D b c)

/-- A nonzero mixed derivative continuous near the base point selects a
single preferred orientation on two sufficiently short parameter intervals.
No joint continuity of the first derivative is assumed. -/
theorem exists_carrier_rectangle_sign {u v : ℝ}
    (hd : ∀ᶠ p in 𝓝 (u, v), HasDerivAt (fun t => D t p.2) (G p.1 p.2) p.1 ∧
      HasDerivAt (G p.1) (H p.1 p.2) p.2)
    (hc : ∀ᶠ p in 𝓝 (u, v), ContinuousAt H.uncurry p) (hne : H u v ≠ 0) :
    ∃ r > 0, CarrierRectangleSign D (Ioo (u-r) (u+r)) (Ioo (v-r) (v+r)) := by
  have hsgn : ∀ᶠ p in 𝓝 (u, v), 0 < H u v * H p.1 p.2 :=
    (hc.self_of_nhds.tendsto.const_mul (H u v)).eventually_const_lt (mul_self_pos.mpr hne)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hd.and (hc.and hsgn))
  refine ⟨r, hr, ?_⟩
  have hrect {a b c d : ℝ} (ha : a ∈ Ioo (u-r) (u+r)) (hb : b ∈ Ioo (u-r) (u+r))
      (hc' : c ∈ Ioo (v-r) (v+r)) (hd' : d ∈ Ioo (v-r) (v+r))
      (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc c d) :
      (HasDerivAt (fun t => D t y) (G x y) x ∧ HasDerivAt (G x) (H x y) y) ∧
        ContinuousAt H.uncurry (x, y) ∧ 0 < H u v * H x y := by
    apply h (y := (x, y))
    rw [Prod.dist_eq, max_lt_iff, ← Metric.mem_ball, ← Metric.mem_ball,
      Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact ⟨Icc_subset_Ioo ha.1 hb.2 hx, Icc_subset_Ioo hc'.1 hd'.2 hy⟩
  rcases lt_or_gt_of_ne hne with hn | hp
  · right
    intro a b c d ha hb hc' hd' hab hcd
    have hh := hrect ha hb hc' hd'
    exact carrier_rectangle_neg hab hcd (fun x hx y hy => (hh x hx y hy).1)
      (fun p h => (hh p.1 h.1 p.2 h.2).2.1.continuousWithinAt)
      (fun x hx y hy => neg_of_mul_pos_right
        (hh x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)).2.2 hn.le)
  · left
    intro a b c d ha hb hc' hd' hab hcd
    have hh := hrect ha hb hc' hd'
    exact carrier_rectangle_pos hab hcd (fun x hx y hy => (hh x hx y hy).1)
      (fun p h => (hh p.1 h.1 p.2 h.2).2.1.continuousWithinAt)
      (fun x hx y hy => pos_of_mul_pos_right
        (hh x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)).2.2 hp.le)

/-- Restrict to the two increasing finite lists in the assignment argument. -/
theorem carrier_rectangle_lists {U V : Set ℝ} (h : CarrierRectangleSign D U V)
    {N : ℕ} {s t : Fin N → ℝ} (hs : StrictMono s) (ht : StrictMono t)
    (hsU : ∀ i, s i ∈ U) (htV : ∀ i, t i ∈ V) :
    (∀ ⦃i j k l : Fin N⦄, i < j → k < l →
      D (s i) (t l) + D (s j) (t k) < D (s i) (t k) + D (s j) (t l)) ∨
    (∀ ⦃i j k l : Fin N⦄, i < j → k < l →
      D (s i) (t k) + D (s j) (t l) < D (s i) (t l) + D (s j) (t k)) := by
  rcases h with hp | hn
  · exact Or.inl fun _ _ _ _ hij hkl => hp (hsU _) (hsU _) (htV _) (htV _) (hs hij) (ht hkl)
  · exact Or.inr fun _ _ _ _ hij hkl => hn (hsU _) (hsU _) (htV _) (htV _) (hs hij) (ht hkl)

#print axioms carrier_rectangle_integral
#print axioms carrier_rectangle_pos
#print axioms carrier_rectangle_neg
#print axioms exists_carrier_rectangle_sign
#print axioms carrier_rectangle_lists
end Wigner.NegativeCorrection
