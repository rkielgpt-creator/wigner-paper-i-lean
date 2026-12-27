module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! The dyadic summation in Supplement Lemma 5.2 (input energy band).
All finite sets of scale pairs are allowed, not only rectangles.
The analytic comparison and high-energy inequalities are explicit inputs;
this is not a formalization of the metaplectic differential or Stein--Street. -/

open Finset
open scoped BigOperators

namespace Wigner.SupplementPV

private theorem finite_geometric_half (s : Finset ℕ) :
    (∑ n ∈ s, (1 / 2 : ℝ)^n) ≤ 2 := by
  calc
    _ ≤ ∑' n : ℕ, (1/2 : ℝ)^n :=
      summable_geometric_two.sum_le_tsum s (fun n _ => by positivity)
    _ = 2 := tsum_geometric_two

private theorem finite_geometric_eighth (s : Finset ℕ) :
    (∑ n ∈ s, (1 / 8 : ℝ)^n) ≤ 8/7 := by
  have h₁ : (0 : ℝ) ≤ 1/8 := by norm_num
  have h₂ : (1/8 : ℝ) < 1 := by norm_num
  calc
    _ ≤ ∑' n : ℕ, (1/8 : ℝ)^n :=
      (summable_geometric_of_lt_one h₁ h₂).sum_le_tsum s (fun n _ => by positivity)
    _ = 8/7 := by rw [tsum_geometric_of_lt_one h₁ h₂]; norm_num

/-- A nonnegative separated bound over a completely arbitrary finite mask. -/
theorem finite_mask_prod_le_dot (s : Finset (ℕ × ℕ)) (a b : ℕ → ℝ)
    (A B : ℝ) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hA : ∀ t : Finset ℕ, (∑ n ∈ t, a n) ≤ A)
    (hB : ∀ t : Finset ℕ, (∑ n ∈ t, b n) ≤ B) :
    (∑ p ∈ s, a p.1 * b p.2) ≤ A*B := by
  classical
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hAn : 0 ≤ A := by simpa using hA ∅
  calc
    _ ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), a p.1 * b p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (ha _) (hb _))
    _ = (∑ i ∈ s.image Prod.fst, a i) * (∑ j ∈ s.image Prod.snd, b j) := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ ≤ A*B := mul_le_mul (hA _) (hB _)
      (Finset.sum_nonneg (fun j _ => hb j)) hAn

/-- `m` counts the dyadic levels below the band pivot; `l` counts the gap
between the two frequencies.  Both exponents are exact. -/
theorem small_comparison_dyadic_sum_dot (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ s, (1/8 : ℝ)^p.1 * (1/2 : ℝ)^p.2) ≤ 16/7 := by
  calc
    _ ≤ (8/7 : ℝ)*2 := finite_mask_prod_le_dot s _ _ _ _
      (fun n => by positivity) (fun n => by positivity)
      finite_geometric_eighth finite_geometric_half
    _ = 16/7 := by norm_num

/-- The large comparison tail uses `j+1≥1` and `l=4(j+1)+k`,
so the original error `2^(3(j+1)-l)` is `2^(-(j+1)-k)`. -/
theorem large_comparison_dyadic_sum_dot (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ s, (1/2 : ℝ)^(p.1+1) * (1/2 : ℝ)^p.2) ≤ 2 := by
  have h : ∀ t : Finset ℕ, (∑ n ∈ t, (1/2 : ℝ)^(n+1)) ≤ 1 := by
    intro t
    simp_rw [_root_.pow_succ, ← Finset.sum_mul]
    nlinarith [finite_geometric_half t]
  calc
    _ ≤ (1:ℝ)*2 := finite_mask_prod_le_dot s _ _ _ _
      (fun n => by positivity) (fun n => by positivity) h finite_geometric_half
    _ = 2 := by norm_num

private theorem finite_weighted_geometric_dot (r : ℝ) (hr : 0 ≤ r)
    (hr₁ : r < 1) (s : Finset ℕ) :
    (∑ j ∈ s, ((j : ℝ)+1) * r^j) ≤ 1/(1-r)^2 := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := r)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁)
  have h' : HasSum (fun j : ℕ => ((j:ℝ)+1)*r^j) (1/(1-r)^2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using h
  exact (h'.summable.sum_le_tsum s (fun j _ => by positivity)).trans_eq h'.tsum_eq

/-- The complementary large bars are genuinely triangular, not a rectangular
truncation: at level `j+1` there are at most `4(j+1)` possible smaller scales. -/
theorem triangular_high_energy_sum_dot
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, p.2 < 4*(p.1+1)) :
    (∑ p ∈ s, r^p.1) ≤ 4/(1-r)^2 := by
  classical
  have hcard (j : ℕ) : (s.filter fun p => p.1 = j).card ≤ 4*(j+1) := by
    have hx := Finset.card_le_card_of_injOn
      (s := s.filter fun p => p.1 = j)
      (t := Finset.range (4*(j+1))) Prod.snd
      (by
        intro p hp
        change p ∈ s.filter (fun p => p.1 = j) at hp
        rcases Finset.mem_filter.mp hp with ⟨hp, hpeq⟩
        exact Finset.mem_range.mpr (by simpa [hpeq] using hs p hp))
      (by
        intro p hp q hq heq
        change p ∈ s.filter (fun p => p.1 = j) at hp
        change q ∈ s.filter (fun p => p.1 = j) at hq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq)
    simpa using hx
  calc
    _ = ∑ j ∈ s.image Prod.fst, ∑ p ∈ s with p.1 = j, r^j := by
      symm
      exact Finset.sum_fiberwise_of_maps_to'
        (fun p hp => Finset.mem_image_of_mem Prod.fst hp) (fun j => r^j)
    _ ≤ ∑ j ∈ s.image Prod.fst, (4*((j:ℝ)+1))*r^j := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      exact_mod_cast hcard j
    _ = 4 * ∑ j ∈ s.image Prod.fst, ((j:ℝ)+1)*r^j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 4/(1-r)^2 := by
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left
        (finite_weighted_geometric_dot r hr hr₁ (s.image Prod.fst)) (by norm_num : (0:ℝ) ≤ 4)

noncomputable def highEnergyRatioDot : ℝ := (2:ℝ)^(-3/8:ℝ)

theorem highEnergyRatio_pos_lt_one_dot :
    0 < highEnergyRatioDot ∧ highEnergyRatioDot < 1 := by
  unfold highEnergyRatioDot
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

/-- For the high-energy interval `2^j < X^(1/3) ≤ 2^(j+1)`,
the larger-variable van der Corput estimate is at most `r^j`,
`X=N·δ³` and `r=2^(-3/8)`. -/
theorem high_energy_dyadic_majorant_dot (X : ℝ) (j : ℕ)
    (hX : (2:ℝ)^(3*j) ≤ X) :
    (1+X)^(-1/8:ℝ) ≤ highEnergyRatioDot^j := by
  have hp : 0 < (2:ℝ)^(3*j) := by positivity
  have hXpos : 0 < 1+X := by linarith
  have hm : (1+X)^(-1/8:ℝ) ≤ ((2:ℝ)^(3*j))^(-1/8:ℝ) := by
    apply Real.rpow_le_rpow_of_nonpos hp (by linarith) (by norm_num)
  calc
    _ ≤ ((2:ℝ)^(3*j))^(-1/8:ℝ) := hm
    _ = highEnergyRatioDot^j := by
      unfold highEnergyRatioDot
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

/-- Exact mathematical band-assembly step of Lemma 5.2, one scale ordering.
The comparator is estimated once over *all* comparison boxes.  `eSmall`
and `eLarge` are its separate error pieces, and `high` the remaining
original boxes.  No assumption of rectangular selection is made. -/
theorem input_band_dyadic_assembly_dot {E : Type*} [SeminormedAddCommGroup E]
    (sSmall sLarge sHigh : Finset (ℕ × ℕ))
    (comp : E) (eSmall eLarge high : ℕ × ℕ → E)
    (C₀ C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcomp : ‖comp‖ ≤ C₀)
    (hSmall : ∀ p ∈ sSmall, ‖eSmall p‖ ≤ C₁*((1/8:ℝ)^p.1*(1/2:ℝ)^p.2))
    (hLarge : ∀ p ∈ sLarge, ‖eLarge p‖ ≤ C₁*((1/2:ℝ)^(p.1+1)*(1/2:ℝ)^p.2))
    (hHighRange : ∀ p ∈ sHigh, p.2 < 4*(p.1+1))
    (hHigh : ∀ p ∈ sHigh, ‖high p‖ ≤ C₂*highEnergyRatioDot^p.1) :
    ‖comp + (∑ p ∈ sSmall, eSmall p) + (∑ p ∈ sLarge, eLarge p)
      + (∑ p ∈ sHigh, high p)‖ ≤ C₀ + C₁*(16/7+2) + C₂*(4/(1-highEnergyRatioDot)^2) := by
  have hsmall : ‖∑ p ∈ sSmall, eSmall p‖ ≤ C₁*(16/7) := calc
    _ ≤ ∑ p ∈ sSmall, ‖eSmall p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ sSmall, C₁*((1/8:ℝ)^p.1*(1/2:ℝ)^p.2) := Finset.sum_le_sum hSmall
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (small_comparison_dyadic_sum_dot _) hC₁
  have hlarge : ‖∑ p ∈ sLarge, eLarge p‖ ≤ C₁*2 := calc
    _ ≤ ∑ p ∈ sLarge, ‖eLarge p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ sLarge, C₁*((1/2:ℝ)^(p.1+1)*(1/2:ℝ)^p.2) := Finset.sum_le_sum hLarge
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (large_comparison_dyadic_sum_dot _) hC₁
  have hhigh : ‖∑ p ∈ sHigh, high p‖ ≤ C₂*(4/(1-highEnergyRatioDot)^2) := calc
    _ ≤ ∑ p ∈ sHigh, ‖high p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ sHigh, C₂*highEnergyRatioDot^p.1 := Finset.sum_le_sum hHigh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (triangular_high_energy_sum_dot _
        highEnergyRatio_pos_lt_one_dot.1.le highEnergyRatio_pos_lt_one_dot.2 _ hHighRange) hC₂
  have h₁ := norm_add_le comp (∑ p ∈ sSmall, eSmall p)
  have h₂ := norm_add_le (comp + (∑ p ∈ sSmall, eSmall p)) (∑ p ∈ sLarge, eLarge p)
  have h₃ := norm_add_le (comp + (∑ p ∈ sSmall, eSmall p) + (∑ p ∈ sLarge, eLarge p))
    (∑ p ∈ sHigh, high p)
  linarith only [h₁,h₂,h₃,hcomp,hsmall,hlarge,hhigh]

#print axioms finite_mask_prod_le_dot
#print axioms small_comparison_dyadic_sum_dot
#print axioms large_comparison_dyadic_sum_dot
#print axioms triangular_high_energy_sum_dot
#print axioms highEnergyRatio_pos_lt_one_dot
#print axioms high_energy_dyadic_majorant_dot
#print axioms input_band_dyadic_assembly_dot

end Wigner.SupplementPV

