module
public import WalkGammaDef

@[expose] public section

/-!
# The first omitted term of the exponential walk series
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 129-135 at bbef314e. The factorial comparison follows the
earlier scalar WalkTruncation argument, with the intermediate ratio explicit.
-/
noncomputable section
namespace Wigner.Walk
open Real

theorem gammaBound_even (n j : ℕ) :
    gammaBound n (2*j) = (n : ℝ)^(2*j) * j.factorial /
      (2^j * ((2*j).factorial : ℝ)) := by
  have he : ((2*j : ℕ) : ℝ)/2 = j := by push_cast; ring
  rw [gammaBound, he, add_comm (1:ℝ), Gamma_nat_eq_factorial, Real.rpow_natCast]

theorem gammaBound_even_le (n j : ℕ) :
    gammaBound n (2*j) ≤ ((n : ℝ)^2 / (2 * (j+1 : ℝ)))^j := by
  have hfac : (j.factorial : ℝ) * (j + 1 : ℝ) ^ j ≤ ((2 * j).factorial : ℝ) := by
    rw [two_mul]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := j) (n := j)
  rw [gammaBound_even, div_pow, ← pow_mul, mul_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (n : ℝ)^(2*j) * 2^j * (j.factorial * (j+1:ℝ)^j) := by ring
    _ ≤ _ := by rw [← mul_assoc ((n : ℝ)^(2*j)) (2^j) ((2*j).factorial : ℝ)]; gcongr

theorem gammaBound_first (n : ℕ) :
    gammaBound n (2*n^2+2) ≤ 1 / (2 : ℝ)^(n^2) / 2 := by
  let j := n^2+1
  rw [show 2*n^2+2 = 2*j by unfold j; ring]
  refine (gammaBound_even_le n j).trans ?_
  have h : (n : ℝ)^2 / (2 * (j+1 : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold j
    push_cast
    linarith
  refine (pow_le_pow_left₀ (by positivity) h j).trans_eq ?_
  unfold j
  rw [div_pow, one_pow, pow_succ, div_mul_eq_div_div]

#print axioms gammaBound_even_le
#print axioms gammaBound_first
end Wigner.Walk
