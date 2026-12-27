module
public import OpposingSaddleScaled

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. The N = 3 annular bounds are summable.
The normalized chart and the annuli yield the same p²/L² error. After
the prefactor the error is O(ρ p²/√L), bounded both by O(√p) and by
O(√L ρ) in the stated range.
-/
noncomputable section
namespace Flandrin.OpposingSaddle
open MeasureTheory Real Set
open scoped SchwartzMap

variable {A : ℝ → 𝓢(ℝ,ℂ)} {a b C p L D ρ : ℝ}

def radius (p : ℝ) (j : ℕ) : ℝ := 2^j / p

theorem annulus_bound (hD : 0 ≤ D) (hp : 0 < p) (hL : p^2 ≤ L) (j : ℕ) :
    D * radius p j ^ 2 * (p / (L * radius p j))^3 ≤
      (D * (p^2/L^2)) * (1/2:ℝ)^j := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h₁ : p^2/L ≤ 1 := (div_le_one hL').mpr hL
  have he : D * radius p j ^ 2 * (p / (L * radius p j))^3 =
      (D * (p^2/L^2)) * (1/2:ℝ)^j * (p^2/L) := by
    unfold radius
    rw [div_pow (1:ℝ),one_pow]
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (by positivity) h₁

theorem annular_sum (hD : 0 ≤ D) (hp : 0 < p) (hL : p^2 ≤ L)
    {e : ℕ → ℂ}
    (he : ∀ j, ‖e j‖ ≤ D * radius p j ^ 2 * (p / (L * radius p j))^3) :
    Summable (fun j => ‖e j‖) ∧ ‖∑' j, e j‖ ≤ 2*D*(p^2/L^2) := by
  have h := hasSum_geometric_two.mul_left (D * (p^2/L^2))
  have hb (j : ℕ) := (he j).trans (annulus_bound hD hp hL j)
  have hs := h.summable.of_nonneg_of_le (fun j => norm_nonneg (e j)) hb
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb h.summable).trans ?_)⟩
  rw [h.tsum_eq]
  exact le_of_eq (by ring)

theorem saddle_and_annuli (hc : Continuous (fun v : ℝ × ℝ => A v.1 v.2))
    (hab : a ≤ b) (hk : ∀ x y, y ∉ Icc a b → A x y = 0)
    (hC : 0 ≤ C) (h : horizontal A C) (h₃ : horizontal (fun x => third (A x)) C)
    (hp : 0 < p) (hL : p^2 ≤ L) (hD : 0 ≤ D) {e : ℕ → ℂ}
    (he : ∀ j, ‖e j‖ ≤ D * radius p j ^ 2 * (p / (L * radius p j))^3) :
    ‖((↑((p^2)⁻¹) : ℂ) * integralXY A (L/p^2) + ∑' j, e j) - (↑(2*π/L):ℂ) * A 0 0‖ ≤
      (2*π*((b-a)*C)*(2*π)^2 + 2*D) * (p^2/L^2) := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  rw [add_sub_right_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (scaled_saddle hc hab hk hC h h₃ hp hL')
    (annular_sum hD hp hL he).2)

theorem expansion_error (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ρ*p^2/√L ≤ √p ∧ ρ*p^2/√L ≤ √L * ρ := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h₂ := (show p^2 ≤ p^3 from pow_le_pow_right₀ hp (by decide)).trans hL
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    refine (mul_le_of_le_one_left (sq_nonneg _) hρ₁).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    convert mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ p) using 1
    ring
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (√L),mul_assoc,← sq, Real.sq_sqrt hL'.le]
    exact mul_le_mul_of_nonneg_left h₂ hρ

#print axioms annular_sum
#print axioms saddle_and_annuli
#print axioms expansion_error
end Flandrin.OpposingSaddle
