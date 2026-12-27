module
public import OpposingWideSeparation
public import OpposingSmallGaussian

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open scoped Real

def ZGood (b p v : ℝ) : Prop := p+v ≤ 1/8 ∨ 32768*b ≤ p+v

def KGood (κ K : ℝ) (P Y : Fin 4 → ℝ) : Prop :=
  (κ/(1+κ))^2/64 ≤ K^2*squareNorm P ∧
      |2*scalarProd P Y/(K*squareNorm P)| ≤ 1/8

theorem z_separation {b a z : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ 1/4)
    (hz : z ∈ Icc (3/8:ℝ) 3) {P B : Fin 4 → ℝ}
    (hg : ZGood b (squareNorm P) (squareNorm B)) :
    (1+squareNorm P+squareNorm B)/(32768*b) ≤ |farDz b a z P B| := by
  have hb' := zero_lt_one.trans_le hb
  have hp := squareNorm_nonneg P
  have hv := squareNorm_nonneg B
  obtain ⟨hl,hu,_⟩ := far_coeff hb ha hz
  rw [div_le_iff₀ (by positivity)]
  rcases hg with h|h
  · have hs : 1/2 ≤ farDz b a z P B := by
      unfold farDz
      linarith only [mul_le_mul_of_nonneg_right hu hv,h,hp]
    linarith only [h,hb,mul_le_mul_of_nonneg_right (hs.trans (le_abs_self _)) hb'.le]
  · have hs := mul_le_mul_of_nonneg_right hl hv
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity))
    unfold farDz
    linarith only [hs,h,hb,hp,mul_le_mul_of_nonneg_right hb hp]

theorem k_separation {κ K k : ℝ} {P Y : Fin 4 → ℝ}
    (hg : KGood κ K P Y) (hk : 3/8 ≤ |k|) :
    1/16 ≤ |k/2 + 2*scalarProd P Y/(K*squareNorm P)| := by
  have h := abs_sub_abs_le_abs_add (k/2) (2*scalarProd P Y/(K*squareNorm P))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h,hk,hg.2]

theorem uniform_direction {b κ K : ℝ} (hb : 1 ≤ b) (hκ : 0 < κ) (hK : κ ≤ K)
    (P Y : Fin 4 → ℝ)
    (hy : squareNorm Y ≤ (hole κ)^2 ∨ (edge b*(1+K))^2 ≤ squareNorm Y) :
    (∀ k : ℝ, |k| ≤ 3 → ZGood b (squareNorm P) (squareNorm (farB K k P Y))) ∨
    KGood κ K P Y := by
  have hk := hκ.trans_le hK
  have hp := squareNorm_nonneg P
  have ht (k : ℝ) (hk' : |k| ≤ 3) :
      (K*k/2)^2 * squareNorm P ≤ 9/4*((1+K)^2*squareNorm P) := by
    have hk₂ := pow_le_pow_left₀ (abs_nonneg k) hk' 2
    rw [sq_abs] at hk₂
    rw [← mul_assoc (9/4)]
    refine mul_le_mul_of_nonneg_right ?_ hp
    nlinarith only [mul_le_mul_of_nonneg_left hk₂ (sq_nonneg K),hk.le]
  rcases hy with hy|hy
  · by_cases h : 1/64 ≤ (1+K)^2*squareNorm P
    · exact Or.inr (far_k_shift hκ hK P Y hy h)
    left
    intro k hkk
    have hr : κ/(1+κ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hs := pow_le_pow_left₀ (by positivity) hr 2
    have hy' : squareNorm Y ≤ 1/16384 := by
      unfold hole at hy
      linarith only [hy,hs]
    have hpp : squareNorm P ≤ (1+K)^2*squareNorm P :=
      le_mul_of_one_le_left hp (by nlinarith only [hk.le,sq_nonneg K])
    exact Or.inl (by linarith only [h,hpp,ht k hkk,hy',(far_quadratic K k P Y).1])
  · left
    intro k hkk
    have hb' := zero_lt_one.trans_le hb
    rw [mul_pow,edge,mul_pow,sq_sqrt hb'.le] at hy
    have hv := squareNorm_nonneg (farB K k P Y)
    have hv' : squareNorm (farB K k P Y) ≤ (1+K)^2*squareNorm (farB K k P Y) :=
      le_mul_of_one_le_left hv (by nlinarith only [hk.le,sq_nonneg K])
    right
    apply le_of_mul_le_mul_left _ (show 0 < (1+K)^2 by positivity)
    linarith only [hy,ht k hkk,hv,hv',(far_quadratic K k P Y).2,
      mul_nonneg (sq_nonneg (1+K)) hb'.le]

/-- Off the physical annulus the choice of IBP variable is independent of z and k. -/
theorem annular_direction {b κ K q : ℝ} (hb : 1 ≤ b) (hκ : 0 < κ) (hK : κ ≤ K)
    (X Y : Four)
    (hy : (annularMask (hole κ) (edge b*(1+K))).fn (‖Y‖^2) ≠ 1) :
    let P := farP q (coord X) (coord Y)
    (∀ k : ℝ, |k| ≤ 3 → ZGood b (squareNorm P) (squareNorm (farB K k P (coord Y)))) ∨
    KGood κ K P (coord Y) := by
  intro P
  apply uniform_direction hb hκ hK
  rw [coord_square]
  have hh : 0 < hole κ := by unfold hole; positivity
  have hk := hκ.trans_le hK
  by_cases hm : hole κ ≤ ‖Y‖
  · right
    have hs : edge b*(1+K) < ‖Y‖ := lt_of_not_ge fun he => hy (annularMask_one hh hm he)
    exact pow_le_pow_left₀ (by unfold edge; positivity) hs.le _
  · exact Or.inl (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hm) _)

#print axioms z_separation
#print axioms k_separation
#print axioms uniform_direction
#print axioms annular_direction
end Wigner.Opposing.Tube.Wide
