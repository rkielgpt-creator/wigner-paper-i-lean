module
public import FixedCountLine

@[expose] public section

/-! # Stability of the selected third derivative on a short line segment -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator

theorem node_lipschitz (x y : ℝ) : |node 1 x - node 1 y| ≤ 2 * |x-y| := by
  have hd (t : ℝ) : ‖deriv (node 1) t‖ ≤ 2 := by
    have h₂ : |(2:ℝ)| = 2 := abs_of_pos zero_lt_two
    have h₀ : |1+t^2| = 1+t^2 := abs_of_pos (by positivity)
    simp only [(node_hasDerivAt 1 t).deriv,Real.norm_eq_abs,one_pow,mul_one,abs_div,
      abs_neg,abs_mul,h₂,abs_pow,h₀]
    rw [div_le_iff₀ (by positivity)]
    have h : |t| ≤ 1+t^2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (t+1),sq_nonneg (t-1)]
    nlinarith only [h,sq_nonneg (t^2),sq_nonneg t]
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (node_hasDerivAt 1 t).differentiableAt) (fun t _ => hd t)
      (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

theorem H_lipschitz {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |H x - H y| ≤ 18 * |x-y| := by
  have hb : |4*(x^2+x*y+y^2)-3*(x+y)| ≤ 18 := by
    rw [abs_le]
    have hx' : 0 ≤ x := hx.1
    have hy' : 0 ≤ y := hy.1
    constructor
    · nlinarith only [hx.2,hy.2,sq_nonneg x,sq_nonneg y,mul_nonneg hx' hy']
    · nlinarith only [hx',hy',pow_le_one₀ hx' hx.2 (n := 2),pow_le_one₀ hy' hy.2 (n := 2),
        (mul_le_of_le_one_left hy' hx.2).trans hy.2]
  rw [show H x-H y = (4*(x^2+x*y+y^2)-3*(x+y))*(x-y) by unfold H;ring,abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem phi3_lipschitz (x y : ℝ) : |phi3 x-phi3 y| ≤ 72 * |x-y| := by
  rw [phi3,phi3,← mul_sub,abs_mul,abs_of_pos zero_lt_two]
  have h := H_lipschitz ⟨(node_pos 1 x).le,node_le_one _ _⟩
    ⟨(node_pos 1 y).le,node_le_one _ _⟩
  linarith only [h,node_lipschitz x y]

variable {ρ : Type*} [Fintype ρ] {m : ℕ}

omit [Fintype ρ] in
theorem row_slice (b : ρ → Vec (m+1)) (j : Fin (m+1)) (w : Vec m) (x y : ℝ) (i : ρ) :
    rowArg b (slice j x w) i - rowArg b (slice j y w) i = b i j * (x-y) := by
  rw [← shifted_slice j w x,← shifted_slice j w y,rowArg_coordShift,rowArg_coordShift]
  ring

theorem phaseThird_variation (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (j : Fin (m+1))
    (w : Vec m) (x y : ℝ) {R S : ℝ} (hs : 0 ≤ S)
    (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i, 0 ≤ b i j)
    (hb' : ∀ i, b i j ≤ S) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3) :
    |phaseThird T energy b j (slice j x w)-phaseThird T energy b j (slice j y w)| ≤
      R^3 * (72 * (S * |x-y|)) := by
  rw [phaseThird_formula,phaseThird_formula,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (energy i * (b i j)^3) * (72 * (S * |x-y|)) := by
      apply Finset.sum_le_sum
      intro i _
      have hp := mul_nonneg (zero_le_one.trans (hE i)) (pow_nonneg (hb i) 3)
      rw [← mul_sub,abs_mul,abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_left _ hp
      apply (phi3_lipschitz _ _).trans
      rw [row_slice,abs_mul,abs_of_nonneg (hb i)]
      gcongr
      exact hb' i
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold cubicWeight at hcol
      linarith only [hcol,htau]

#print axioms phaseThird_variation
end Flandrin.FixedCount.Oscillation
