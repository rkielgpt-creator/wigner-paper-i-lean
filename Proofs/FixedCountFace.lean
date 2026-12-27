module
public import FixedCountDifference

@[expose] public section

/-! # Expanding a multiplier at the coordinate faces -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open Finset Oscillator

variable {ι : Type*} [DecidableEq ι]

def mask (s : Finset ι) (y : ι → ℝ) (i : ι) : ℝ := if i ∈ s then 0 else y i

def delta (s : Finset ι) (f : (ι → ℝ) → ℂ) (y : ι → ℝ) : ℂ :=
  ∑ t ∈ s.powerset, (-1:ℂ)^t.card * f (mask t y)

theorem mask_union (s t : Finset ι) (y : ι → ℝ) :
    mask s (mask t y) = mask (s ∪ t) y := by
  funext i
  by_cases hi : i ∈ s <;> simp [mask,hi]

theorem mask_empty (y : ι → ℝ) : mask ∅ y = y := by ext i;simp [mask]

theorem mask_le (s : Finset ι) (y : ι → ℝ) (i : ι) : |mask s y i| ≤ |y i| := by
  unfold mask
  split <;> simp

theorem continuous_mask (s : Finset ι) : Continuous (mask s) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ s <;> simp [mask,h,continuous_apply,continuous_const]

theorem delta_empty (f : (ι → ℝ) → ℂ) (y : ι → ℝ) : delta ∅ f y = f y := by
  simp [delta,mask_empty]

theorem powerset_add {s : Finset ι} {j : ι} (hj : j ∉ s) (F : Finset ι → ℂ) :
    ∑ t ∈ (insert j s).powerset, F t = ∑ t ∈ s.powerset, (F t + F (insert j t)) := by
  have hd : Disjoint s.powerset (s.powerset.image (insert j)) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨u,_,hu⟩ := mem_image.mp ht'
    exact hj (mem_powerset.mp ht (hu ▸ mem_insert_self _ _))
  have he : Set.InjOn (insert j) (s.powerset : Set (Finset ι)) := by
    intro t ht u hu htu
    have ht' : j ∉ t := fun h => hj (mem_powerset.mp ht h)
    have hu' : j ∉ u := fun h => hj (mem_powerset.mp hu h)
    simpa only [erase_insert ht',erase_insert hu'] using congrArg (fun x : Finset ι => x.erase j) htu
  rw [powerset_insert,sum_union hd,sum_image he,sum_add_distrib]

theorem mask_insert (s : Finset ι) (j : ι) (y : ι → ℝ) :
    mask (insert j s) y = mask s (mask {j} y) := by
  rw [mask_union,union_singleton]

theorem delta_insert {s : Finset ι} {j : ι} (hj : j ∉ s)
    (f : (ι → ℝ) → ℂ) (y : ι → ℝ) :
    delta (insert j s) f y = delta s f y - delta s f (mask {j} y) := by
  rw [delta,powerset_add hj,delta,delta,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have h : j ∉ t := fun h => hj (mem_powerset.mp ht h)
  rw [card_insert_of_notMem h,pow_succ,mask_insert]
  ring

theorem expansion (s : Finset ι) (f : (ι → ℝ) → ℂ) (y : ι → ℝ) :
    ∑ t ∈ s.powerset, delta t f (mask (s \ t) y) = f y := by
  induction s using Finset.induction_on with
  | empty => simp [delta_empty,mask_empty]
  | @insert j s hj ih =>
    rw [powerset_add hj,← ih]
    apply sum_congr rfl
    intro t ht
    have h : j ∉ t := fun h => hj (mem_powerset.mp ht h)
    rw [insert_sdiff_of_notMem s h,insert_sdiff_insert,sdiff_insert_of_notMem hj,
      delta_insert h,mask_union, singleton_union]
    ring

variable [Fintype ι]

theorem delta_norm (s : Finset ι) {f : (ι → ℝ) → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) (y : ι → ℝ) :
    ‖delta s f y‖ ≤ 2 ^ Fintype.card ι := by
  unfold delta
  refine (norm_sum_le_of_le _ (n := fun _ => 1) (fun i _ => by simpa [norm_mul] using hf (mask i y))).trans ?_
  simp only [sum_const,card_powerset,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (card_le_univ _)

theorem delta_norm_le {s : Finset ι} {j : ι} (hj : j ∈ s)
    (f : (ι → ℝ) → ℂ) (y : ι → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t : Finset ι, ‖f (mask t y)-f (mask t (mask {j} y))‖ ≤ B) :
    ‖delta s f y‖ ≤ 2 ^ Fintype.card ι * B := by
  rw [← insert_erase hj,delta_insert (notMem_erase _ _),delta,delta,← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => B) (fun t _ => ?_)).trans ?_
  · rw [← mul_sub,norm_mul]
    simpa using h t
  · simp only [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _)) hb

#print axioms expansion
end Flandrin.FixedCount.Difference
