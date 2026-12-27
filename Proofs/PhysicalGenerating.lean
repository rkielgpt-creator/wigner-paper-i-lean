module
public import HermiteOrthonormal

@[expose] public section

/-!
# The full two-variable Hermite generating function for the Wigner transform

A geometric majorant for the normalized Taylor weights and the uniform
pointwise estimate give absolute convergence for arbitrary complex arguments.
-/

noncomputable section
namespace Wigner.Fock

open Real MeasureTheory
open scoped ComplexConjugate

def weight (u : ℂ) (n : ℕ) : ℂ := u ^ n / (√(n.factorial : ℝ) : ℂ)

theorem weight_summable (u : ℂ) : Summable (fun n => ‖weight u n‖) := by
  have hs := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (exp (2 * ‖u‖^2))
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [weight, norm_div, norm_pow, Complex.norm_of_nonneg (sqrt_nonneg _), div_pow,
    sq_sqrt (by positivity), mul_pow, sq (exp _), ← exp_add, show 2 * ‖u‖^2 + 2 * ‖u‖^2 =
      4 * ‖u‖^2 by ring, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  have h := pow_div_factorial_le_exp (4 * ‖u‖^2) (by positivity) n
  rw [mul_pow] at h
  have ht : ((1/2:ℝ) ^ n) ^ 2 = (4 ^ n : ℝ)⁻¹ := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, show (1/2:ℝ)^2 = 4⁻¹ by norm_num, inv_pow]
  rw [ht, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_trans _ h
  exact le_of_eq (by ring)

theorem wigner_series_summable {h : ℝ} (hh : 0 < h) (q p : ℝ) (u v : ℂ) :
    Summable (fun i : ℕ × ℕ => weight u i.1 * weight v i.2 *
      wigner h (hermite h i.1) (hermite h i.2) q p) := by
  have hs := ((weight_summable u).mul_norm (weight_summable v)).mul_right (1/(π*h))
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (wigner_bound hh q p _ _) (norm_nonneg _)

theorem wigner_column_sum {h : ℝ} (hh : 0 < h) (q p : ℝ) (u v : ℂ) (m : ℕ) :
    HasSum (fun n => weight u n * weight v m * wigner h (hermite h n) (hermite h m) q p)
      ((v ^ m / (m.factorial:ℂ)) / ((π:ℂ)*h) * column (phase h (coordinate q p)) m u) := by
  apply ((hasSum_coeff (column_entire (phase h (coordinate q p)) m) u).mul_left _).congr_fun
  intro n
  rw [wigner_eq_cross hh, weight, weight, cross]
  have hn : (√(n.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show √(n.factorial : ℝ) ≠ 0 by positivity)
  have hm : (√(m.factorial : ℝ) : ℂ) ^ 2 = (m.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ m.factorial by positivity)
  push_cast
  rw [← hm]
  simp only [div_eq_mul_inv, sq]
  field_simp

theorem wigner_generating {h : ℝ} (hh : 0 < h) (q p : ℝ) (u v : ℂ) :
    HasSum (fun i : ℕ × ℕ => weight u i.1 * weight v i.2 *
        wigner h (hermite h i.1) (hermite h i.2) q p)
      (((π:ℂ)*h)⁻¹ * Complex.exp (-((‖phase h (coordinate q p)‖ ^ 2 / 2 : ℝ) : ℂ) +
        conj (phase h (coordinate q p)) * u + phase h (coordinate q p) * v - u*v)) := by
  let w := phase h (coordinate q p)
  let F := fun i : ℕ × ℕ => weight u i.1 * weight v i.2 *
    wigner h (hermite h i.1) (hermite h i.2) q p
  let G := fun m : ℕ => v^m / (m.factorial:ℂ) / ((π:ℂ)*h) * column w m u
  have H : HasSum G (((π:ℂ)*h)⁻¹ *
      Complex.exp (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + conj w * u + w * v - u*v)) := by
    have he : HasSum (fun m : ℕ => ((w-u)*v)^m / m.factorial) (Complex.exp ((w-u)*v)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [show -((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + conj w * u + w*v - u*v =
        (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + conj w*u) + (w-u)*v by ring,
      Complex.exp_add]
    apply ((he.mul_left _).mul_left _).congr_fun
    intro m
    unfold G column
    rw [mul_pow]
    ring
  have hs : Summable F := wigner_series_summable hh q p u v
  apply (Equiv.prodComm ℕ ℕ).hasSum_iff.mp
  apply hs.prod_symm.hasSum_iff.mpr
  rw [hs.prod_symm.tsum_prod]
  change (∑' m, ∑' n, F (n,m)) = _
  have e (m : ℕ) : (∑' n, F (n,m)) = G m := (wigner_column_sum hh q p u v m).tsum_eq
  simp_rw [e]
  exact H.tsum_eq

#print axioms wigner_generating

end Wigner.Fock
