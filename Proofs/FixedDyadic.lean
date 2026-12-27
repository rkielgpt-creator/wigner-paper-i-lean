module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Dyadic summation for the fixed-count multiplier

The two parameters are the largest nonnegative scale N and the total
depth A of the small coordinates. A product of two summable sequences
controls both the oscillatory estimate and the mixed difference estimate.
The constants do not depend on the dimension or on the oscillator data.
-/
noncomputable section
namespace Wigner.FixedCount
open Real Finset

/-- Absorb a polynomial without losing uniformity in its degree. -/
theorem absorb_power {x c B : ℝ} {k : ℕ} (hx : 0 ≤ x)
    (hB : 0 < B) (hk : (k : ℝ) ≤ c*B) :
    x^k * exp (-(c*x)) ≤ B^k := by
  have h : x ≤ B * exp (x/B) := by
    rw [mul_comm, ← div_le_iff₀ hB]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  calc
    _ ≤ (B * exp (x/B))^k * exp (-(c*x)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h k) (exp_pos _).le
    _ = B^k * exp ((k:ℝ) * (x/B) - c*x) := by
      rw [mul_pow, mul_assoc, ← exp_natCast_mul, ← exp_add, sub_eq_add_neg]
    _ ≤ B^k := by
      apply mul_le_of_le_one_right (by positivity)
      rw [exp_le_one_iff, sub_nonpos, ← mul_div_assoc, div_le_iff₀ hB]
      nlinarith only [mul_le_mul_of_nonneg_right hk hx]

def BoxBound (m : ℕ) (C c x b : ℝ) : Prop :=
  (x ≤ C*(m:ℝ)^5 ∧ b ≤ 1) ∨
    ∃ t : ℝ, 0 ≤ t ∧ t^5 = x ∧ b ≤ exp (-(c*t))

theorem box_power {m : ℕ} {C c B x b : ℝ}
    (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hB : 5 ≤ B) (hC : C ≤ B) (hBc : 30 ≤ c*B)
    (hb : BoxBound m C c x b) :
    x^(2*m+4) * b ≤ (B*m)^(5*(2*m+4)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < B := by linarith
  have hBm : 0 < B*m := by positivity
  rcases hb with ⟨h,hb⟩ | ⟨t,ht,rfl,hb⟩
  · have h' : x ≤ (B*m)^5 := by
      rw [mul_pow]
      exact h.trans (mul_le_mul_of_nonneg_right
        (hC.trans (le_self_pow₀ (by linarith : 1 ≤ B) (by decide : (5:ℕ) ≠ 0))) (by positivity))
    rw [pow_mul]
    exact (mul_le_of_le_one_right (by positivity) hb).trans
      (pow_le_pow_left₀ (by linarith) h' _)
  · rw [←pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    apply absorb_power ht hBm
    push_cast
    nlinarith only [hm',mul_le_mul_of_nonneg_right hBc (by positivity : (0:ℝ) ≤ m)]

/-- A single separable majorant for all dyadic scales. The bound
in the second argument is the mixed-difference estimate with the
powers of two expressed in exponential notation. -/
theorem box_majorant {m : ℕ} {C c B x y b w : ℝ} (hm : 1 ≤ m)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hB : 5 ≤ B) (hC : C ≤ B)
    (hBc : 30 ≤ c*B) (hB₂ : 12 ≤ log 2 * B)
    (hb : BoxBound m C c x b) (hw : 0 ≤ w) (hw₁ : w ≤ b)
    (hw₂ : w ≤ exp (log 2 * (2*m*(x-1)-(y-1)))) :
    x^m * y^m * w ≤ (B*m)^(33*m) / (x^2 * y^2) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hBm : 1 ≤ B*m := by nlinarith
  rw [le_div_iff₀ (by positivity : 0 < x^2 * y^2)]
  have he : x^m * y^m * w * (x^2*y^2) = x^(m+2)*y^(m+2)*w := by
    rw [pow_add,pow_add]; ring
  rw [he]
  by_cases hs : y ≤ 4*m*x
  · have hs' : y ≤ B*m*x := hs.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hx'.le)
    calc
      _ ≤ x^(m+2)*(B*m*x)^(m+2)*w := by gcongr
      _ = (B*m)^(m+2) * (x^(2*m+4)*w) := by
        rw [show 2*m+4 = m+2+(m+2) by omega,pow_add x (m+2),mul_pow];ring
      _ ≤ (B*m)^(m+2) * (B*m)^(5*(2*m+4)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw₁ (by positivity)).trans
          (box_power hm hx hB hC hBc hb)) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ hBm (by omega)
  · have hxy : x ≤ y := by nlinarith
    have hlog : 0 < log 2 := log_pos (by norm_num)
    have he' : w ≤ exp (-(log 2 / 2*y)) := by
      refine hw₂.trans (exp_le_exp.mpr ?_)
      rw [show -(log 2/2*y) = log 2 * (-y/2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hlog.le
    calc
      _ ≤ y^(m+2)*y^(m+2)*w := by gcongr
      _ = y^(2*m+4)*w := by rw [←pow_add,show m+2+(m+2)=2*m+4 by omega]
      _ ≤ y^(2*m+4)*exp (-(log 2/2*y)) := by gcongr
      _ ≤ (B*m)^(2*m+4) := by
        apply absorb_power hy'.le (by linarith : 0 < B*m)
        push_cast
        nlinarith only [hm',mul_le_mul_of_nonneg_right hB₂ (by positivity : (0:ℝ) ≤ m)]
      _ ≤ _ := pow_le_pow_right₀ hBm (by omega)

/-- An elementary partial sum bound by telescoping. -/
theorem reciprocal_square_bound (n : ℕ) :
    ∑ i ∈ range n, 1/((i:ℝ)+1)^2 ≤ 2 := by
  have aux : ∑ i ∈ range n, 1/((i:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      refine (add_le_add_left ih _).trans ?_
      have h0 : 0 ≤ (n:ℝ) := by positivity
      field_simp
      nlinarith
  exact aux.trans (sub_le_self _ (by positivity))

/-- Uniform for every rectangular partial sum, hence also for every
finite choice of the truncation scales. The factor 4^m counts signs
and choices of the small set. -/
theorem fixed_dyadic_sum {m : ℕ} {C c B : ℝ} (hm : 1 ≤ m)
    (hB : 5 ≤ B) (hC : C ≤ B) (hBc : 30 ≤ c*B) (hB₂ : 12 ≤ log 2 * B)
    (b : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hb : ∀ N : ℕ, BoxBound m C c ((N:ℝ)+1) (b N))
    (hw : ∀ N A, 0 ≤ w N A) (hw₁ : ∀ N A, w N A ≤ b N)
    (hw₂ : ∀ N A, w N A ≤ exp (log 2 * (2*m*N-A:ℝ)))
    (p q : ℕ) :
    ∑ N ∈ range p, ∑ A ∈ range q, 4^m * ((N:ℝ)+1)^m * ((A:ℝ)+1)^m * w N A
      ≤ (B*m)^(35*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hBm : 4 ≤ B*m := by nlinarith
  let K : ℝ := 4^m * (B*m)^(33*m)
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ N ∈ range p, ∑ A ∈ range q,
        K * (1/((N:ℝ)+1)^2) * (1/((A:ℝ)+1)^2) := by
      refine sum_le_sum fun N _ => sum_le_sum fun A _ => ?_
      have h := box_majorant hm (by simp : 1 ≤ (N:ℝ)+1)
        (by simp : 1 ≤ (A:ℝ)+1) hB hC hBc hB₂ (hb N) (hw N A) (hw₁ N A)
        (by simpa only [add_sub_cancel_right] using hw₂ N A)
      rw [mul_assoc,mul_assoc,←mul_assoc (((N:ℝ)+1)^m)]
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4^m)).trans_eq ?_
      unfold K
      rw [div_mul_eq_div_div]
      ring
    _ = K * (∑ N ∈ range p, 1/((N:ℝ)+1)^2) * (∑ A ∈ range q, 1/((A:ℝ)+1)^2) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ K*2*2 := by
      have hp := reciprocal_square_bound p
      have hq := reciprocal_square_bound q
      gcongr
    _ = 4^(m+1)*(B*m)^(33*m) := by unfold K; rw [pow_succ];ring
    _ ≤ (B*m)^(m+1)*(B*m)^(33*m) := by gcongr
    _ ≤ _ := by rw [←pow_add];exact pow_le_pow_right₀ (by linarith) (by omega)

#print axioms absorb_power
#print axioms box_power
#print axioms box_majorant
#print axioms reciprocal_square_bound
#print axioms fixed_dyadic_sum
end Wigner.FixedCount
