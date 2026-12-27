module
public import WignerSupplementMultivariateLeadingDiagramDot
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators

/-- One integer dominates every bounded-degree radix and component position. -/
def paperMultiPrimaryWeightDot (n m D : ℕ) : ℕ :=
  (m + 1) * (D + 2) ^ n + (m + 1)

def paperMultiDivisionWeightDot (n m D : ℕ) : PaperMultiExponentDot n :=
  fun i => paperMultiPrimaryWeightDot n m D + (m + 1) * (D + 2) ^ (i : ℕ)

def paperMultiExponentWeightDot {n : ℕ} (w a : PaperMultiExponentDot n) : ℕ :=
  ∑ i, w i * a i

def paperMultiWeightedOrderDot {n m : ℕ} (w : PaperMultiExponentDot n)
    (a : PaperMultiTermDot n m) : ℕ :=
  paperMultiExponentWeightDot w a.1 + (a.2 : ℕ)

theorem paperMultiDivisionWeight_pos_dot (n m D : ℕ) (i : Fin n) :
    0 < paperMultiDivisionWeightDot n m D i := by
  unfold paperMultiDivisionWeightDot paperMultiPrimaryWeightDot
  omega

theorem paperMultiWeightedOrder_shift_dot {n m : ℕ}
    (w u : PaperMultiExponentDot n) (a : PaperMultiTermDot n m) :
    paperMultiWeightedOrderDot w (paperMultiShiftTermDot u a) =
      paperMultiWeightedOrderDot w a + paperMultiExponentWeightDot w u := by
  simp only [paperMultiWeightedOrderDot, paperMultiExponentWeightDot,
    paperMultiShiftTermDot, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
  ac_rfl

theorem paperMultiWeightedOrder_degree_le_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (hw : ∀ i, 0 < w i)
    (a : PaperMultiTermDot n m) :
    paperMultiTotalDegreeDot a.1 ≤ paperMultiWeightedOrderDot w a := by
  unfold paperMultiTotalDegreeDot paperMultiWeightedOrderDot paperMultiExponentWeightDot
  calc
    (∑ i, a.1 i) ≤ ∑ i, w i * a.1 i := by
      apply Finset.sum_le_sum
      intro i _
      exact (one_mul (a.1 i)).symm.le.trans (Nat.mul_le_mul_right (a.1 i) (hw i))
    _ ≤ (∑ i, w i * a.1 i) + (a.2 : ℕ) := Nat.le_add_right _ _

theorem paperMultiDivisionWeight_expansion_dot {n m D : ℕ}
    (a : PaperMultiTermDot n m) :
    paperMultiWeightedOrderDot (paperMultiDivisionWeightDot n m D) a =
      paperMultiPrimaryWeightDot n m D * paperMultiTotalDegreeDot a.1 +
        paperMultiSecondaryWeightDot (D + 2) a := by
  let K := paperMultiPrimaryWeightDot n m D
  let B := D + 2
  change (∑ i : Fin n, (K + (m+1)*B^(i:ℕ))*a.1 i) + (a.2:ℕ) =
    K*(∑ i : Fin n, a.1 i) + ((m+1)*(∑ i : Fin n, a.1 i*B^(i:ℕ)) + (a.2:ℕ))
  calc
    (∑ i : Fin n, (K + (m+1)*B^(i:ℕ))*a.1 i) + (a.2:ℕ) =
        (∑ i : Fin n, (K*a.1 i + (m+1)*(a.1 i*B^(i:ℕ)))) + (a.2:ℕ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = K*(∑ i : Fin n, a.1 i) +
        ((m+1)*(∑ i : Fin n, a.1 i*B^(i:ℕ)) + (a.2:ℕ)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      ac_rfl

theorem paperMultiSecondary_lt_primary_dot {n m D : ℕ}
    (a : PaperMultiTermDot n m) (ha : paperMultiTotalDegreeDot a.1 ≤ D) :
    paperMultiSecondaryWeightDot (D + 2) a < paperMultiPrimaryWeightDot n m D := by
  have haB : ∀ i, a.1 i < D + 2 := by
    intro i
    have hi := (paperMultiCoord_le_degree_dot a.1 i).trans ha
    omega
  have hc := paperMultiRadix_bound_dot a.1 haB
  unfold paperMultiSecondaryWeightDot paperMultiPrimaryWeightDot
  have hj : (a.2 : ℕ) < m+1 := Nat.lt_trans a.2.isLt (Nat.lt_succ_self m)
  calc
    (m + 1) * paperMultiRadixDot (D + 2) a.1 + (a.2 : ℕ) <
        (m + 1) * paperMultiRadixDot (D + 2) a.1 + (m + 1) :=
      Nat.add_lt_add_left hj _
    _ = (m + 1) * (paperMultiRadixDot (D + 2) a.1 + 1) := by ring
    _ ≤ (m + 1) * (D + 2)^n := Nat.mul_le_mul_left _ hc
    _ < (m + 1) * (D + 2)^n + (m + 1) := by omega

/-- It is enough to bound the leading degree, not the tail degree.
All larger total degrees are dominated by the primary weight. -/
theorem paperMultiPositiveWeight_separates_tail_dot {n m D : ℕ}
    {a b : PaperMultiTermDot n m}
    (ha : paperMultiTotalDegreeDot a.1 ≤ D)
    (h : paperMultiInitialLtDot a b) :
    paperMultiWeightedOrderDot (paperMultiDivisionWeightDot n m D) a <
      paperMultiWeightedOrderDot (paperMultiDivisionWeightDot n m D) b := by
  let K := paperMultiPrimaryWeightDot n m D
  let B := D+2
  simp only [paperMultiDivisionWeight_expansion_dot]
  change K*paperMultiTotalDegreeDot a.1 + paperMultiSecondaryWeightDot B a <
    K*paperMultiTotalDegreeDot b.1 + paperMultiSecondaryWeightDot B b
  rcases h with hd | ⟨hd, hs⟩
  · have hsec : paperMultiSecondaryWeightDot B a < K :=
      paperMultiSecondary_lt_primary_dot a ha
    calc
      K*paperMultiTotalDegreeDot a.1 + paperMultiSecondaryWeightDot B a <
          K*paperMultiTotalDegreeDot a.1 + K := Nat.add_lt_add_left hsec _
      _ = K*(paperMultiTotalDegreeDot a.1+1) := by ring
      _ ≤ K*paperMultiTotalDegreeDot b.1 := Nat.mul_le_mul_left _ hd
      _ ≤ K*paperMultiTotalDegreeDot b.1 + paperMultiSecondaryWeightDot B b :=
        Nat.le_add_right _ _
  · have hb : paperMultiTotalDegreeDot b.1 ≤ D := hd ▸ ha
    have haB : ∀ i, a.1 i < B := by
      intro i
      have hi := (paperMultiCoord_le_degree_dot a.1 i).trans ha
      dsimp [B]
      omega
    have hbB : ∀ i, b.1 i < B := by
      intro i
      have hi := (paperMultiCoord_le_degree_dot b.1 i).trans hb
      dsimp [B]
      omega
    rw [hd]
    exact Nat.add_lt_add_left (paperMultiSecondaryWeight_lt_dot haB hbB hs) _

theorem paperMultiFiniteLeads_positive_weight_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) :
    ∃ w : PaperMultiExponentDot n, (∀ i, 0 < w i) ∧
      ∀ p ∈ F, ∀ l, paperMultiInitialLtDot p l →
        paperMultiWeightedOrderDot w p < paperMultiWeightedOrderDot w l := by
  let D := F.sup (fun p => paperMultiTotalDegreeDot p.1)
  refine ⟨paperMultiDivisionWeightDot n m D, paperMultiDivisionWeight_pos_dot n m D, ?_⟩
  intro p hp l hl
  exact paperMultiPositiveWeight_separates_tail_dot
    (show paperMultiTotalDegreeDot p.1 ≤ D from Finset.le_sup (f := fun q => paperMultiTotalDegreeDot q.1) hp) hl

/-- Actual real absolute convergence on a positive isotropic radius.
This is an archimedean summability condition, not adic formal convergence. -/
def paperMultiConvergentArrayDot {n m : ℕ}
    (f : PaperMultiTermDot n m → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun a => |f a| * r ^ paperMultiTotalDegreeDot a.1)

/-- Unweighted coefficients are divided by the nonzero leading coefficient,
and the leading monomial is removed. -/
noncomputable def paperMultiNormalizedTailDot {n m : ℕ}
    (f : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (a : PaperMultiTermDot n m) : ℝ :=
  if a = l then 0 else f a / f l

theorem paperMultiNormalizedTail_support_dot {n m : ℕ}
    {f : PaperMultiTermDot n m → ℝ} {l a : PaperMultiTermDot n m}
    (hl : paperMultiLeadingDot f l)
    (ha : paperMultiNormalizedTailDot f l a ≠ 0) :
    paperMultiInitialLtDot l a := by
  classical
  have hne : a ≠ l := by
    intro h
    exact ha (by simp [paperMultiNormalizedTailDot, h])
  have hfa : f a ≠ 0 := by
    intro h
    exact ha (by simp [paperMultiNormalizedTailDot, hne, h])
  exact hl.2 a hfa hne

theorem paperMultiNormalizedTail_restore_dot {n m : ℕ}
    (f : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (hl : f l ≠ 0) (a : PaperMultiTermDot n m) :
    f a / f l = (if a = l then 1 else 0) + paperMultiNormalizedTailDot f l a := by
  classical
  by_cases h : a = l
  · subst a
    simp [paperMultiNormalizedTailDot, hl]
  · simp [paperMultiNormalizedTailDot, h]

theorem paperSmallBase_pow_antitone_dot (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : t^b ≤ t^a := by
  have hpow : t^(b-a) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht ht1 (b-a)
  calc
    t^b = t^a*t^(b-a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ t^a*1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg ht _)
    _ = t^a := mul_one _

theorem paperMultiWeightedConvergent_of_radius_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (hw : ∀ i, 0 < w i)
    (f : PaperMultiTermDot n m → ℝ) {r t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (htr : t ≤ r)
    (hr : Summable (fun a => |f a| * r ^ paperMultiTotalDegreeDot a.1)) :
    Summable (fun a => |f a| * t ^ paperMultiWeightedOrderDot w a) := by
  apply hr.of_nonneg_of_le
  · intro a
    positivity
  · intro a
    exact mul_le_mul_of_nonneg_left
      ((paperSmallBase_pow_antitone_dot t ht.le ht1
        (paperMultiWeightedOrder_degree_le_dot w hw a)).trans
        (pow_le_pow_left₀ ht.le htr _)) (abs_nonneg _)

theorem paperMultiWeightedTail_summable_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (f : PaperMultiTermDot n m → ℝ)
    (l : PaperMultiTermDot n m) {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun a => |f a| * t ^ paperMultiWeightedOrderDot w a)) :
    Summable (fun a => |paperMultiNormalizedTailDot f l a| *
      t ^ paperMultiWeightedOrderDot w a) := by
  classical
  apply (hs.mul_left (|f l|⁻¹)).of_nonneg_of_le
  · intro a
    positivity
  · intro a
    by_cases h : a = l
    · simp only [paperMultiNormalizedTailDot, ite_eq_left h, abs_zero, zero_mul]
      positivity
    · rw [paperMultiNormalizedTailDot, ite_eq_right h, abs_div, div_eq_mul_inv]
      exact le_of_eq (by ring)

/-- Termwise and summed geometric tail reduction under an extra radial
contraction. The integer gap above the leading weighted order is at least one. -/
theorem paperWeightedTail_shrink_dot {I : Type*}
    (a : I → ℝ) (w : I → ℕ) (L : ℕ) (t₀ s : ℝ)
    (ht : 0 < t₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hGap : ∀ k, a k ≠ 0 → L < w k)
    (hSum : Summable (fun k => |a k| * t₀ ^ w k)) :
    Summable (fun k => |a k| * (s*t₀) ^ w k) ∧
      (∑' k, |a k| * (s*t₀)^w k) ≤
        s^(L+1) * (∑' k, |a k| * t₀^w k) := by
  have hle : ∀ k, |a k| * (s*t₀)^w k ≤
      s^(L+1) * (|a k| * t₀^w k) := by
    intro k
    by_cases h : a k = 0
    · simp [h]
    · rw [mul_pow]
      calc
        |a k| * (s^w k * t₀^w k) = s^w k * (|a k| * t₀^w k) := by ring
        _ ≤ s^(L+1) * (|a k| * t₀^w k) :=
          mul_le_mul_of_nonneg_right
            (paperSmallBase_pow_antitone_dot s hs.le hs1 (hGap k h)) (by positivity)
  have hM := hSum.mul_left (s^(L+1))
  have hA : Summable (fun k => |a k| * (s*t₀)^w k) :=
    hM.of_nonneg_of_le (fun _ => by positivity) hle
  refine ⟨hA, ?_⟩
  calc
    (∑' k, |a k| * (s*t₀)^w k) ≤
        ∑' k, s^(L+1) * (|a k| *t₀^w k) := hA.tsum_le_tsum hle hM
    _ = s^(L+1) * (∑' k, |a k| *t₀^w k) := hSum.tsum_mul_left _

/-- Finitely many convergent normalized tails admit one smaller radius where
each weighted absolute tail norm is at most half its weighted leading norm. -/
theorem paperFiniteWeightedTails_common_small_dot {I J : Type*} [Fintype I]
    (a : I → J → ℝ) (w : J → ℕ) (L : I → ℕ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₀one : t₀ ≤ 1)
    (hGap : ∀ i k, a i k ≠ 0 → L i < w k)
    (hS : ∀ i, Summable (fun k => |a i k| * t₀^w k)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ t₀ ∧ t ≤ 1 ∧
      ∀ i, Summable (fun k => |a i k| *t^w k) ∧
        (∑' k, |a i k| *t^w k) ≤ (1/2:ℝ)*t^L i := by
  classical
  let C (i : I) : ℝ := (∑' k, |a i k| *t₀^w k) / t₀^L i
  let A : ℝ := ∑ i, C i
  have hC : ∀ i, 0 ≤ C i := by
    intro i
    exact div_nonneg (tsum_nonneg (fun k => by positivity)) (pow_nonneg ht₀.le _)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => hC i)
  have hCA (i : I) : C i ≤ A :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  let s : ℝ := 1 / (2*(A+1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A+1))).2
    nlinarith
  have hhalf (i : I) : s*C i ≤ (1/2:ℝ) := by
    have he : s*C i = C i / (2*(A+1)) := by dsimp [s]; ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A+1))).2
    linarith [hCA i]
  have htt : s*t₀ ≤ t₀ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 ht₀.le
  refine ⟨s*t₀, mul_pos hs ht₀, htt, htt.trans ht₀one, ?_⟩
  intro i
  obtain ⟨hSum, hest⟩ := paperWeightedTail_shrink_dot (a i) w (L i)
    t₀ s ht₀ hs hs1 (hGap i) (hS i)
  have hCeq : C i * t₀^L i = ∑' k, |a i k| *t₀^w k := by
    dsimp [C]
    field_simp [ne_of_gt (pow_pos ht₀ _)]
  refine ⟨hSum, ?_⟩
  calc
    (∑' k, |a i k| *(s*t₀)^w k) ≤
      s^(L i+1)*(∑' k, |a i k| *t₀^w k) := hest
    _ = (s*C i)*(s*t₀)^L i := by rw [← hCeq, pow_succ, mul_pow]; ring
    _ ≤ (1/2:ℝ)*(s*t₀)^L i :=
      mul_le_mul_of_nonneg_right (hhalf i) (by positivity)

/-- Choose the radius after the actual finite original vectors but before
taking any quotient. No convergence or rank hypothesis on a quotient is used. -/
theorem paperMultiOriginalLeads_small_weighted_tails_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (g : F → PaperMultiTermDot n m → ℝ)
    (hLead : ∀ p : F, paperMultiLeadingDot (g p) p.1)
    (hConv : ∀ p : F, paperMultiConvergentArrayDot (g p)) :
    ∃ (w : PaperMultiExponentDot n) (t : ℝ),
      (∀ i, 0 < w i) ∧ 0 < t ∧ t ≤ 1 ∧
      (∀ p ∈ F, ∀ k, paperMultiInitialLtDot p k →
        paperMultiWeightedOrderDot w p < paperMultiWeightedOrderDot w k) ∧
      ∀ p : F,
        Summable (fun k => |g p k| *t^paperMultiWeightedOrderDot w k) ∧
        Summable (fun k => |paperMultiNormalizedTailDot (g p) p.1 k| *
          t^paperMultiWeightedOrderDot w k) ∧
        (∑' k, |paperMultiNormalizedTailDot (g p) p.1 k| *
          t^paperMultiWeightedOrderDot w k) ≤ (1/2:ℝ)*t^paperMultiWeightedOrderDot w p.1 := by
  classical
  obtain ⟨w, hw, hSep⟩ := paperMultiFiniteLeads_positive_weight_dot F
  let r (p : F) : ℝ := Classical.choose (hConv p)
  have hr (p : F) : 0 < r p := (Classical.choose_spec (hConv p)).1
  have hS (p : F) : Summable (fun k => |g p k| *r p^paperMultiTotalDegreeDot k.1) :=
    (Classical.choose_spec (hConv p)).2
  let T : Finset ℝ := insert 1 (Finset.univ.image r)
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let t₀ := T.min' hT
  have ht₀ : 0 < t₀ := by
    have hmem : t₀ ∈ T := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hi ▸ hr i
  have ht₀one : t₀ ≤ 1 := Finset.min'_le T _ (Finset.mem_insert_self _ _)
  have ht₀r (p : F) : t₀ ≤ r p :=
    Finset.min'_le T _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩))
  have hRaw (p : F) : Summable (fun k => |g p k| *t₀^paperMultiWeightedOrderDot w k) :=
    paperMultiWeightedConvergent_of_radius_dot w hw (g p) ht₀ ht₀one (ht₀r p) (hS p)
  let a (p : F) := paperMultiNormalizedTailDot (g p) p.1
  have hGap : ∀ (p : F) k, a p k ≠ 0 →
      paperMultiWeightedOrderDot w p.1 < paperMultiWeightedOrderDot w k := by
    intro p k hk
    exact hSep p.1 p.2 k (paperMultiNormalizedTail_support_dot (hLead p) hk)
  obtain ⟨t, ht, htt₀, htone, hSmall⟩ := paperFiniteWeightedTails_common_small_dot
    a (paperMultiWeightedOrderDot w) (fun p : F => paperMultiWeightedOrderDot w p.1)
    t₀ ht₀ ht₀one hGap
    (fun p => paperMultiWeightedTail_summable_dot w (g p) p.1 ht₀ (hRaw p))
  refine ⟨w, t, hw, ht, htone, hSep, fun p => ?_⟩
  exact ⟨paperMultiWeightedConvergent_of_radius_dot w hw (g p) ht htone
    (htt₀.trans (ht₀r p)) (hS p), (hSmall p).1, (hSmall p).2⟩

#print axioms paperMultiDivisionWeight_pos_dot
#print axioms paperMultiWeightedOrder_shift_dot
#print axioms paperMultiWeightedOrder_degree_le_dot
#print axioms paperMultiDivisionWeight_expansion_dot
#print axioms paperMultiSecondary_lt_primary_dot
#print axioms paperMultiPositiveWeight_separates_tail_dot
#print axioms paperMultiFiniteLeads_positive_weight_dot
#print axioms paperMultiNormalizedTail_support_dot
#print axioms paperMultiNormalizedTail_restore_dot
#print axioms paperSmallBase_pow_antitone_dot
#print axioms paperMultiWeightedConvergent_of_radius_dot
#print axioms paperMultiWeightedTail_summable_dot
#print axioms paperWeightedTail_shrink_dot
#print axioms paperFiniteWeightedTails_common_small_dot
#print axioms paperMultiOriginalLeads_small_weighted_tails_dot

end Wigner.SupplementPV.AnalyticGerms
