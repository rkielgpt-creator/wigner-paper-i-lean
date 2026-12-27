module
public import FixedCountAmplitude

@[expose] public section

/-! # Variation of the complete signed amplitude -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem inverse_prod_le {y : ι → ℝ} (hy : ∀ i, 1 ≤ |y i|) :
    |(∏ i, y i)⁻¹| ≤ 1 := by
  rw [abs_inv,Finset.abs_prod]
  exact inv_le_one_of_one_le₀ (Finset.one_le_prod₀ fun i _ => hy i)

theorem inverse_prod_variation {y z : ι → ℝ} (j : ι)
    (hy : ∀ i, 1 ≤ |y i|) (hz : ∀ i, 1 ≤ |z i|)
    (he : ∀ i, i ≠ j → y i = z i) :
    |(∏ i, y i)⁻¹-(∏ i, z i)⁻¹| ≤ |y j-z j| := by
  classical
  let s := Finset.univ.erase j
  have h : ∏ i ∈ s, z i = ∏ i ∈ s, y i :=
    Finset.prod_congr rfl fun i hi => (he i (Finset.ne_of_mem_erase hi)).symm
  have h₀ : |(∏ i ∈ s, y i)⁻¹| ≤ 1 := by
    rw [abs_inv, Finset.abs_prod]
    exact inv_le_one_of_one_le₀ (Finset.one_le_prod₀ fun i _ => hy i)
  have hm := abs_pos.mp (zero_lt_one.trans_le (hy j))
  have hn := abs_pos.mp (zero_lt_one.trans_le (hz j))
  rw [← Finset.prod_erase_mul _ y (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ z (Finset.mem_univ j),h,
      mul_inv_rev,mul_inv_rev,← sub_mul,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) h₀).trans
  rw [show (y j)⁻¹ - (z j)⁻¹ = (z j-y j)/(y j*z j) by field_simp,
    abs_div,abs_mul,abs_sub_comm]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (hy j) (hz j))

theorem damping_le_one (b : ρ → ι → ℝ) (y : ι → ℝ) :
    Real.exp (-damping b y/2) ≤ 1 := by
  have h : 0 ≤ damping b y := Z_nonneg (rows b y)
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem amplitude_le_one (b : ρ → ι → ℝ) {y : ι → ℝ} (hy : ∀ i, 1 ≤ |y i|) :
    |amplitude b y| ≤ 1 := by
  rw [amplitude,div_eq_mul_inv,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (inverse_prod_le hy)).trans
    (damping_le_one b y)

variable {m : ℕ}

theorem amplitude_variation (b : ρ → Vec (m+1)) (j : Fin (m+1)) (w : Vec m)
    (x y : ℝ) {S : ℝ} (hp : ∀ i k, 0 ≤ b i k) (hb : ∀ k, columnSq b k ≤ S^2)
    (hx : ∀ k, |slice j x w k| ∈ Icc (1:ℝ) 2)
    (hy : ∀ k, |slice j y w k| ∈ Icc (1:ℝ) 2) :
    |amplitude b (slice j x w)-amplitude b (slice j y w)| ≤
      (1+2*((m:ℝ)+1)*S^2)*|x-y| := by
  let Y := slice j x w
  let Z' := slice j y w
  let A := Real.exp (-damping b Y/2)
  let B := Real.exp (-damping b Z'/2)
  let C := (∏ i, Y i)⁻¹
  let D := (∏ i, Z' i)⁻¹
  have hG : |C-D| ≤ |x-y| := by
    have he : ∀ k, k ≠ j → Y k = Z' k := by
      intro k hk
      unfold Y Z'
      rw [← slice_update j y x,Function.update_of_ne hk]
    have h := inverse_prod_variation j (fun k => (hx k).1) (fun k => (hy k).1) he
    rwa [slice_self,slice_self] at h
  have hE : |A-B| ≤ 2*((m:ℝ)+1)*S^2*|x-y| := by
    have hY : 0 ≤ damping b Y := Z_nonneg (rows b Y)
    have hZ : 0 ≤ damping b Z' := Z_nonneg (rows b Z')
    refine (exp_contraction (x := -damping b Y/2) (y := -damping b Z'/2)
      (by linarith) (by linarith)).trans ?_
    rw [← sub_div,neg_sub_neg,abs_div,show |(2:ℝ)| = 2 from abs_of_pos zero_lt_two,abs_sub_comm]
    have hv := damping_variation b j Y Z' hp hb zero_le_two
      (fun k => (hx k).2) (fun k => (hy k).2) (row_slice b j w x y)
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hv
    linarith only [hv]
  have hD : |D| ≤ 1 := inverse_prod_le fun k => (hy k).1
  have hA : |A| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)];exact damping_le_one b Y
  rw [amplitude,amplitude,div_eq_mul_inv,div_eq_mul_inv]
  change |A*C-B*D| ≤ _
  rw [show A*C-B*D = A*(C-D)+(A-B)*D by ring,add_mul,one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hA).trans hG)
    ((mul_le_of_le_one_right (abs_nonneg _) hD).trans hE)

#print axioms amplitude_variation
end Flandrin.FixedCount.Oscillation
