module
public import HermitePosition

@[expose] public section

/-!
# Finite physical Hermite moment inequalities

For a lower bound, pair the m-th position power of a wave with the sum of
all waves in the reachable index interval.  Each ladder step contributes
two nonnegative terms, so the pairing grows at least geometrically.
Cauchy and Bessel cost only the length of this interval.  The upper bound
uses the triangle inequality in L².  No path counting limit is needed.
-/
noncomputable section
namespace Wigner.Fock
open MeasureTheory Filter Real Finset
open scoped ComplexConjugate

def positionPower (h : ℝ) (n m : ℕ) (x : ℝ) : ℂ := (x : ℂ)^m * hermite h n x

theorem positionPower_succ {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    positionPower h n (m+1) =
      (√(h*((n:ℝ)+1)/2):ℂ) • positionPower h (n+1) m +
      (√(h*n/2):ℂ) • positionPower h (n-1) m := by
  funext x
  simp only [positionPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  rw [mul_assoc, hermite_position hh]
  ring

theorem positionPower_memLp {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    MemLp (positionPower h n m) 2 := by
  induction m generalizing n with
  | zero =>
    unfold positionPower
    simpa using hermite_memLp hh n
  | succ m ih =>
    rw [positionPower_succ hh]
    exact ((ih (n+1)).const_smul _).add ((ih (n-1)).const_smul _)

def positionLp {h : ℝ} (hh : 0 < h) (n m : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (positionPower_memLp hh n m).toLp _

theorem positionLp_zero {h : ℝ} (hh : 0 < h) (n : ℕ) :
    positionLp hh n 0 = hermiteLp hh n := by
  apply Lp.ext
  filter_upwards [(positionPower_memLp hh n 0).coeFn_toLp, (hermite_memLp hh n).coeFn_toLp]
    with x hx hy
  rw [positionLp, hermiteLp, hx, hy]
  simp [positionPower]

theorem positionLp_succ {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    positionLp hh n (m+1) =
      (√(h*((n:ℝ)+1)/2):ℂ) • positionLp hh (n+1) m +
      (√(h*n/2):ℂ) • positionLp hh (n-1) m := by
  apply Lp.ext
  apply Filter.EventuallyEq.trans (positionPower_memLp hh n (m+1)).coeFn_toLp
  apply Filter.EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
  filter_upwards [Lp.coeFn_smul (√(h*((n:ℝ)+1)/2):ℂ) (positionLp hh (n+1) m),
    Lp.coeFn_smul (√(h*n/2):ℂ) (positionLp hh (n-1) m),
    (positionPower_memLp hh (n+1) m).coeFn_toLp,
    (positionPower_memLp hh (n-1) m).coeFn_toLp] with x hu hd h₁ h₂
  rw [positionPower_succ hh, Pi.add_apply, Pi.add_apply, hu, hd]
  simp only [Pi.smul_apply, positionLp, h₁, h₂]

def hermiteMoment (h : ℝ) (n m : ℕ) : ℝ :=
  ∫ x : ℝ, (x^2)^m * ‖hermite h n x‖^2

theorem positionPower_sq (h x : ℝ) (n m : ℕ) :
    ‖positionPower h n m x‖^2 = (x^2)^m * ‖hermite h n x‖^2 := by
  rw [positionPower, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, Nat.mul_comm, pow_mul, sq_abs]

theorem moment_integrable {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    Integrable (fun x : ℝ => (x^2)^m * ‖hermite h n x‖^2) := by
  have H := positionPower_memLp hh n m
  simpa only [positionPower_sq] using
    (memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H

theorem moment_norm {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    hermiteMoment h n m = ‖positionLp hh n m‖^2 := by
  have he : inner ℂ (positionLp hh n m) (positionLp hh n m) = (‖positionLp hh n m‖ : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K _
  apply Complex.ofReal_injective
  rw [hermiteMoment, ← integral_complex_ofReal, Complex.ofReal_pow,
    ← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(positionPower_memLp hh n m).coeFn_toLp] with x hx
  rw [positionLp, hx, RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow,
    positionPower_sq]

private theorem sqrt_twice (y : ℝ) : √(2*y) = 2 * √(y/2) := by
  rw [show 2*y = 2^2 * (y/2) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]

private theorem position_upper {h : ℝ} (hh : 0 < h) (b n m : ℕ) (hu : n+m ≤ b) :
    ‖positionLp hh n m‖ ≤ (2*√(h*b/2))^m := by
  induction m generalizing n with
  | zero =>
    rw [positionLp_zero, pow_zero, (hermiteLp_orthonormal hh).norm_eq_one]
  | succ m ih =>
    rw [positionLp_succ, pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_of_nonneg (sqrt_nonneg _),
      Complex.norm_of_nonneg (sqrt_nonneg _)]
    have h₁ : (n:ℝ)+1 ≤ b := by exact_mod_cast (show n+1 ≤ b by omega)
    have h₂ : (n:ℝ) ≤ b := by linarith
    have ha := mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hh.le) (by norm_num : (0:ℝ) ≤ 2)))
      (ih (n+1) (by omega)) (norm_nonneg _) (sqrt_nonneg _)
    have hb := mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ hh.le) (by norm_num : (0:ℝ) ≤ 2)))
      (ih (n-1) (by omega)) (norm_nonneg _) (sqrt_nonneg _)
    exact (add_le_add ha hb).trans (by ring_nf; exact le_rfl)

theorem moment_upper {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    hermiteMoment h n m ≤ (2*h*((n:ℝ)+m))^m := by
  have hu := position_upper hh (n+m) n m le_rfl
  rw [Nat.cast_add, ← sqrt_twice _] at hu
  rw [moment_norm hh]
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (by positivity), mul_assoc]

private def packetPair {h : ℝ} (hh : 0 < h) (a b n m : ℕ) : ℝ :=
  ∑ i ∈ Icc a b, (inner ℂ (hermiteLp hh i) (positionLp hh n m)).re

private theorem packetPair_lower {h : ℝ} (hh : 0 < h) (a b n m : ℕ)
    (hl : a+m ≤ n) (hu : n+m ≤ b) :
    (2*√(h*a/2))^m ≤ packetPair hh a b n m := by
  induction m generalizing n with
  | zero =>
    have hn : n ∈ Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
    simp [packetPair, positionLp_zero, orthonormal_iff_ite.mp (hermiteLp_orthonormal hh), hn,
      apply_ite Complex.re]
  | succ m ih =>
    have h₁ : (a:ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
    have h₂ : (a:ℝ) ≤ (n:ℝ)+1 := by linarith
    have ha := mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ hh.le) (by norm_num : (0:ℝ) ≤ 2)))
      (ih (n+1) (by omega) (by omega)) (by positivity) (sqrt_nonneg _)
    have hb := mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hh.le) (by norm_num : (0:ℝ) ≤ 2)))
      (ih (n-1) (by omega) (by omega)) (by positivity) (sqrt_nonneg _)
    unfold packetPair at *
    simp only [positionLp_succ, inner_add_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul, sum_add_distrib, ← Finset.mul_sum]
    rw [pow_succ]
    exact le_trans (by ring_nf; exact le_rfl) (add_le_add ha hb)

private theorem packetPair_upper {h : ℝ} (hh : 0 < h) (a b n m : ℕ) :
    (packetPair hh a b n m)^2 ≤ ((Icc a b).card:ℝ) * hermiteMoment h n m := by
  let f := fun i => inner ℂ (hermiteLp hh i) (positionLp hh n m)
  have h := sum_mul_sq_le_sq_mul_sq (Icc a b) (fun _ => (1:ℝ)) (fun i => (f i).re)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  rw [moment_norm hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (g := fun i => ‖f i‖^2) ?_).trans
    ((hermiteLp_orthonormal hh).sum_inner_products_le _)
  intro i _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

theorem moment_lower {h : ℝ} (hh : 0 < h) (n m : ℕ) (hm : m ≤ n) :
    (2*h*((n:ℝ)-m))^m ≤ (2*(m:ℝ)+1) * hermiteMoment h n m := by
  have h₁ := packetPair_lower hh (n-m) (n+m) n m (by omega) le_rfl
  rw [← sqrt_twice _] at h₁
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
    (packetPair_upper hh (n-m) (n+m) n m)
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (by positivity), Nat.card_Icc,
    show n+m+1-(n-m) = 2*m+1 by omega, Nat.cast_sub hm] at h₂
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_assoc] using h₂

#print axioms positionLp_succ
#print axioms moment_integrable
#print axioms moment_norm
#print axioms moment_lower
#print axioms moment_upper
end Wigner.Fock
