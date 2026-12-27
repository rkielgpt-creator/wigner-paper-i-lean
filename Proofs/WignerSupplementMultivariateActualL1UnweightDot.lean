module
public import WignerSupplementMultivariateL1ConeBanachDivisionDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators ENNReal Classical

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- Scalar convergent coefficient arrays use actual real absolute summability
at some positive radius, just like the vector coefficient arrays. -/
def paperMultiConvergentScalarDot {n : ℕ} (f : PaperMultiExponentDot n → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun a => |f a| * r^paperMultiTotalDegreeDot a)

theorem paperMultiExponentWeight_le_cap_dot {n : ℕ}
    (w : PaperMultiExponentDot n) (M : ℕ) (hM : ∀ i, w i ≤ M)
    (a : PaperMultiExponentDot n) :
    paperMultiExponentWeightDot w a ≤ M*paperMultiTotalDegreeDot a := by
  unfold paperMultiExponentWeightDot paperMultiTotalDegreeDot
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hM i))

/-- Any actual weighted ℓ¹ sequence unweights to a truly convergent ordinary
coefficient array at a positive isotropic radius, whenever the weight is
bounded above by a fixed linear degree plus a fixed component offset. -/
theorem paperRealL1Unweight_convergent_dot {I : Type*}
    (x : PaperRealL1Dot I) (W deg : I → ℕ) (M c : ℕ)
    (t : ℝ) (ht : 0 < t) (htone : t ≤ 1)
    (hW : ∀ i, W i ≤ M*deg i+c) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun i => |x i / t^W i| * r^deg i) := by
  refine ⟨t^M, pow_pos ht _, ?_⟩
  have hle (i : I) : |x i / t^W i| * (t^M)^deg i ≤ (t^c)⁻¹*|x i| := by
    have hpow : t^(M*deg i+c) ≤ t^W i :=
      paperSmallBase_pow_antitone_dot t ht.le htone (hW i)
    have hdiv : t^(M*deg i) / t^W i ≤ 1/t^c := by
      apply (div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _)).2
      rw [←pow_add, one_mul]
      exact hpow
    calc
      |x i / t^W i| * (t^M)^deg i =
          |x i| *(t^(M*deg i)/t^W i) := by
        rw [abs_div, abs_of_pos (pow_pos ht _), pow_mul]
        ring
      _ ≤ |x i| *(1/t^c) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ = (t^c)⁻¹*|x i| := by rw [one_div,mul_comm]
  exact ((paperRealL1_abs_summable_dot x).mul_left (t^c)⁻¹).of_nonneg_of_le
    (fun _ => by positivity) hle

noncomputable def paperMultiUnweightVectorDot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) : ℝ :=
  x k / t^paperMultiWeightedOrderDot w k

noncomputable def paperMultiUnweightQuotientDot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (l : PaperMultiTermDot n m)
    (x : PaperRealL1Dot (PaperMultiExponentDot n)) (u : PaperMultiExponentDot n) : ℝ :=
  x u / t^(paperMultiWeightedOrderDot w l + paperMultiExponentWeightDot w u)

theorem paperMultiUnweightVector_restore_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) :
    paperMultiUnweightVectorDot w t x k * t^paperMultiWeightedOrderDot w k = x k :=
  div_mul_cancel₀ _ (ne_of_gt (pow_pos ht _))

theorem paperMultiUnweightQuotient_restore_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t) (l : PaperMultiTermDot n m)
    (x : PaperRealL1Dot (PaperMultiExponentDot n)) (u : PaperMultiExponentDot n) :
    paperMultiUnweightQuotientDot w t l x u *
      t^(paperMultiWeightedOrderDot w l+paperMultiExponentWeightDot w u) = x u :=
  div_mul_cancel₀ _ (ne_of_gt (pow_pos ht _))

theorem paperMultiUnweightVector_convergent_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t) (htone : t ≤ 1)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiConvergentArrayDot (paperMultiUnweightVectorDot w t x) := by
  let M := Finset.univ.sup w
  have hM (i : Fin n) : w i ≤ M := Finset.le_sup (Finset.mem_univ i)
  have hcap (k : PaperMultiTermDot n m) :
      paperMultiWeightedOrderDot w k ≤ M*paperMultiTotalDegreeDot k.1+m := by
    exact Nat.add_le_add (paperMultiExponentWeight_le_cap_dot w M hM k.1) k.2.isLt.le
  exact paperRealL1Unweight_convergent_dot x (paperMultiWeightedOrderDot w)
    (fun k => paperMultiTotalDegreeDot k.1) M m t ht htone hcap

theorem paperMultiUnweightQuotient_convergent_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t) (htone : t ≤ 1)
    (l : PaperMultiTermDot n m) (x : PaperRealL1Dot (PaperMultiExponentDot n)) :
    paperMultiConvergentScalarDot (paperMultiUnweightQuotientDot w t l x) := by
  let M := Finset.univ.sup w
  have hM (i : Fin n) : w i ≤ M := Finset.le_sup (Finset.mem_univ i)
  have hcap (u : PaperMultiExponentDot n) :
      paperMultiWeightedOrderDot w l+paperMultiExponentWeightDot w u ≤
        M*paperMultiTotalDegreeDot u+paperMultiWeightedOrderDot w l := by
    rw [add_comm (paperMultiWeightedOrderDot w l)]
    exact Nat.add_le_add_right (paperMultiExponentWeight_le_cap_dot w M hM u) _
  exact paperRealL1Unweight_convergent_dot x
    (fun u => paperMultiWeightedOrderDot w l+paperMultiExponentWeightDot w u)
    paperMultiTotalDegreeDot M (paperMultiWeightedOrderDot w l) t ht htone hcap

/-- Building the actual weighted input from any true summability receipt. -/
noncomputable def paperMultiWeightVectorDot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (f : PaperMultiTermDot n m → ℝ)
    (hf : Summable (fun k => |f k| *t^paperMultiWeightedOrderDot w k)) :
    PaperRealL1Dot (PaperMultiTermDot n m) :=
  paperRealL1OfArrayDot (fun k => f k*t^paperMultiWeightedOrderDot w k)
    (by simpa only [abs_mul, abs_of_pos (pow_pos ht _)] using hf)

theorem paperMultiUnweight_weight_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (f : PaperMultiTermDot n m → ℝ)
    (hf : Summable (fun k => |f k| *t^paperMultiWeightedOrderDot w k)) :
    paperMultiUnweightVectorDot w t (paperMultiWeightVectorDot w t ht f hf) = f := by
  funext k
  change (f k * t^paperMultiWeightedOrderDot w k) / t^paperMultiWeightedOrderDot w k = f k
  field_simp [ne_of_gt (pow_pos ht (paperMultiWeightedOrderDot w k))]

/-- The actual normalized weighted tail is one genuine ℓ¹ vector. The fixed
leading monomial has been divided out here, not in any formal completion. -/
noncomputable def paperMultiWeightedTailVectorDot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (g : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (hs : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k)) :
    PaperRealL1Dot (PaperMultiTermDot n m) := by
  let a (k : PaperMultiTermDot n m) := paperMultiNormalizedTailDot g l k *
    t^paperMultiWeightedOrderDot w k
  have hA : Summable (fun k => |a k|) := by
    simpa only [a, abs_mul, abs_of_pos (pow_pos ht _)] using hs
  refine paperRealL1OfArrayDot (fun k => a k / t^paperMultiWeightedOrderDot w l) ?_
  simpa only [abs_mul, abs_inv, abs_of_pos (pow_pos ht _), div_eq_mul_inv] using
    hA.mul_right ((t^paperMultiWeightedOrderDot w l)⁻¹)

theorem paperMultiWeightedTailVector_apply_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (g : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (hs : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k)) (k : PaperMultiTermDot n m) :
    paperMultiWeightedTailVectorDot w t ht g l hs k =
      paperMultiNormalizedTailDot g l k*t^paperMultiWeightedOrderDot w k /
        t^paperMultiWeightedOrderDot w l := rfl

theorem paperMultiWeightedTailVector_norm_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (g : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (hs : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k)) :
    ‖paperMultiWeightedTailVectorDot w t ht g l hs‖ =
      (∑' k, |paperMultiNormalizedTailDot g l k| *t^paperMultiWeightedOrderDot w k) /
        t^paperMultiWeightedOrderDot w l := by
  rw [paperRealL1_norm_tsum_dot]
  simp only [paperMultiWeightedTailVector_apply_dot, abs_inv, abs_mul,
    abs_of_pos (pow_pos ht _), div_eq_mul_inv]
  exact hs.tsum_mul_right _

theorem paperMultiWeightedTailVector_half_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (g : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m)
    (hs : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k))
    (hSmall : (∑' k, |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k) ≤ (1/2:ℝ)*t^paperMultiWeightedOrderDot w l) :
    ‖paperMultiWeightedTailVectorDot w t ht g l hs‖ ≤ (1/2:ℝ) := by
  rw [paperMultiWeightedTailVector_norm_dot]
  exact (div_le_iff₀ (pow_pos ht _)).2 hSmall

theorem paperMultiWeightedTailSmall_shrink_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (g : PaperMultiTermDot n m → ℝ)
    (l : PaperMultiTermDot n m) (t₀ t : ℝ) (ht₀ : 0 < t₀) (ht : 0 < t)
    (htt₀ : t ≤ t₀)
    (hGap : ∀ k, paperMultiNormalizedTailDot g l k ≠ 0 →
      paperMultiWeightedOrderDot w l < paperMultiWeightedOrderDot w k)
    (hS : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t₀^paperMultiWeightedOrderDot w k))
    (hSmall : (∑' k, |paperMultiNormalizedTailDot g l k| *
      t₀^paperMultiWeightedOrderDot w k) ≤ (1/2:ℝ)*t₀^paperMultiWeightedOrderDot w l) :
    Summable (fun k => |paperMultiNormalizedTailDot g l k| *t^paperMultiWeightedOrderDot w k) ∧
    (∑' k, |paperMultiNormalizedTailDot g l k| *t^paperMultiWeightedOrderDot w k) ≤
      (1/2:ℝ)*t^paperMultiWeightedOrderDot w l := by
  let s := t/t₀
  let L := paperMultiWeightedOrderDot w l
  have hs : 0 < s := div_pos ht ht₀
  have hsone : s ≤ 1 := (div_le_iff₀ ht₀).2 (by simpa only [one_mul] using htt₀)
  have hrad : s*t₀=t := div_mul_cancel₀ _ ht₀.ne'
  obtain ⟨hA,hB⟩ := paperWeightedTail_shrink_dot
    (paperMultiNormalizedTailDot g l) (paperMultiWeightedOrderDot w) L
    t₀ s ht₀ hs hsone hGap hS
  rw [hrad] at hA hB
  refine ⟨hA, ?_⟩
  calc
    (∑' k, |paperMultiNormalizedTailDot g l k| *t^paperMultiWeightedOrderDot w k) ≤
        s^(L+1)*(∑' k, |paperMultiNormalizedTailDot g l k| *t₀^paperMultiWeightedOrderDot w k) := hB
    _ ≤ s^(L+1)*((1/2:ℝ)*t₀^L) := mul_le_mul_of_nonneg_left hSmall (pow_nonneg hs.le _)
    _ = (1/2:ℝ)*s*(s*t₀)^L := by rw [pow_succ,mul_pow]; ring
    _ ≤ (1/2:ℝ)*t^L := by
      rw [hrad]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsone (by norm_num : 0≤(1/2:ℝ)))
        (pow_nonneg ht.le _)

#print axioms paperMultiExponentWeight_le_cap_dot
#print axioms paperRealL1Unweight_convergent_dot
#print axioms paperMultiUnweightVector_convergent_dot
#print axioms paperMultiUnweightQuotient_convergent_dot
#print axioms paperMultiUnweight_weight_dot
#print axioms paperMultiWeightedTailVector_norm_dot
#print axioms paperMultiWeightedTailVector_half_dot
#print axioms paperMultiWeightedTailSmall_shrink_dot

end Wigner.SupplementPV.AnalyticGerms
