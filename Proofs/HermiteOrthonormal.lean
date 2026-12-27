module
public import PhysicalMehler
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Hermite orthonormality and the uniform Wigner bound

The Wigner integral at the origin is the parity pairing.  Its already
computed generating coefficient is diagonal, giving orthonormality without
any separate appeal to Hermite orthogonality.
-/

noncomputable section
namespace Wigner.Fock

open Real MeasureTheory
open scoped ComplexConjugate

theorem hermite_continuous (h : ℝ) (n : ℕ) : Continuous (hermite h n) :=
  continuous_const.mul (packet_coeff_continuous h n)

theorem hermite_parity (h x : ℝ) (n : ℕ) :
    hermite h n (-x) = (-1 : ℂ) ^ n * hermite h n x := by
  have he : packet h (-x) = fun u => packet h x (-1*u) := by
    funext u
    unfold packet
    congr 1
    push_cast
    ring
  unfold hermite
  rw [← project_coeff (packet_entire h (-x)), he, project_rotate (by simp),
    project_coeff (packet_entire h x)]
  ring

theorem origin_coeff (n m : ℕ) :
    coeff (column 0 m) n = if n = m then (-1 : ℂ) ^ m else 0 := by
  have he : column 0 m = fun u => (-1:ℂ) ^ m * u ^ m := by
    funext u
    simp [column, ← mul_pow]
  rw [← project_coeff (column_entire 0 m), he, project_mul,
    project_coeff (by fun_prop), coeff, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst n
    simp [show (m.factorial:ℂ) ≠ 0 by exact_mod_cast (Nat.factorial_ne_zero m)]
  · simp [h]

theorem origin_cross (h : ℝ) (n m : ℕ) :
    cross h 0 n m = ((π:ℂ)*h)⁻¹ * (-1:ℂ)^m * (if n = m then 1 else 0) := by
  rw [cross, show phase h 0 = 0 by simp [phase], origin_coeff]
  by_cases e : n = m
  · subst n
    have hn : √(m.factorial : ℝ) ≠ 0 := by positivity
    rw [div_self hn]
    simp [div_eq_mul_inv]
  · simp [e]

theorem wigner_origin (h : ℝ) (n m : ℕ) :
    wigner h (hermite h n) (hermite h m) 0 0 =
      ((π:ℂ)*h)⁻¹ * (-1:ℂ)^m * ∫ x : ℝ, hermite h n x * conj (hermite h m x) := by
  have he (y : ℝ) :
      oscillation h 0 y * hermite h n (0+y/2) * conj (hermite h m (0-y/2)) =
        (-1:ℂ)^m * (hermite h n (y/2) * conj (hermite h m (y/2))) := by
    rw [zero_sub, hermite_parity]
    simp [oscillation, mul_left_comm]
  unfold wigner
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_div
    (fun x => hermite h n x * conj (hermite h m x)) 2, Complex.real_smul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast
  simp only [mul_inv_rev]
  ring

theorem hermite_orthonormal {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    (∫ x : ℝ, hermite h n x * conj (hermite h m x)) = if n = m then 1 else 0 := by
  have hn : ((π:ℂ)*h)⁻¹ * (-1:ℂ)^m ≠ 0 := by
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero hp hh')) (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hn
  rw [← wigner_origin, wigner_eq_cross hh, show coordinate 0 0 = 0 by simp [coordinate],
    origin_cross]

theorem hermite_mass {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (∫ x : ℝ, ‖hermite h n x‖ ^ 2) = 1 := by
  have H := hermite_orthonormal hh n n
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, ite_true] at H
  exact_mod_cast H

theorem hermite_memLp {h : ℝ} (hh : 0 < h) (n : ℕ) : MemLp (hermite h n) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (hermite_continuous h n).aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero (by rw [hermite_mass hh]; norm_num)

theorem wigner_bound {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    ‖wigner h (hermite h n) (hermite h m) q p‖ ≤ 1 / (π*h) := by
  let F := fun y => ‖hermite h n (q+y/2)‖ ^ 2
  let G := fun y => ‖hermite h m (q-y/2)‖ ^ 2
  have hF : (∫ y : ℝ, F y) = 2 := by
    unfold F
    rw [Measure.integral_comp_div (fun x => ‖hermite h n (q+x)‖ ^ 2) 2,
        integral_add_left_eq_self (fun x => ‖hermite h n x‖ ^ 2) q, hermite_mass hh]
    norm_num
  have hG : (∫ y : ℝ, G y) = 2 := by
    unfold G
    rw [Measure.integral_comp_div (fun x => ‖hermite h m (q-x)‖ ^ 2) 2,
        integral_sub_left_eq_self (fun x => ‖hermite h m x‖ ^ 2) volume q, hermite_mass hh]
    norm_num
  have hfi : Integrable F := Integrable.of_integral_ne_zero (by rw [hF]; norm_num)
  have hgi : Integrable G := Integrable.of_integral_ne_zero (by rw [hG]; norm_num)
  have hB : ‖∫ y : ℝ, oscillation h p y * hermite h n (q+y/2) *
      conj (hermite h m (q-y/2))‖ ≤ 2 := by
    refine (norm_integral_le_of_norm_le ((hfi.add hgi).div_const 2) ?_).trans ?_
    · filter_upwards with y
      rw [norm_mul, norm_mul, oscillation_norm, one_mul, RCLike.norm_conj]
      dsimp only [F, G, Pi.add_apply]
      linarith only [sq_nonneg (‖hermite h n (q+y/2)‖ - ‖hermite h m (q-y/2)‖)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add hfi hgi, hF, hG]
      norm_num
  rw [wigner, norm_mul, norm_inv, show 2*(π:ℂ)*h = ((2*π*h:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hB (by positivity)).trans
  exact le_of_eq (by field_simp)

def hermiteLp {h : ℝ} (hh : 0 < h) (m : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (hermite_memLp hh m).toLp _

theorem hermiteLp_orthonormal {h : ℝ} (hh : 0 < h) : Orthonormal ℂ (hermiteLp hh) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def, show (if i = j then (1:ℂ) else 0) = (if j = i then 1 else 0) by simp only [eq_comm (a := i)], ← hermite_orthonormal hh j i]
  apply integral_congr_ae
  filter_upwards [(hermite_memLp hh i).coeFn_toLp, (hermite_memLp hh j).coeFn_toLp] with x hi hj
  unfold hermiteLp
  rw [hi, hj, RCLike.inner_apply]

theorem hermite_bessel {h : ℝ} (hh : 0 < h) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun i => ‖inner ℂ (hermiteLp hh i) f‖ ^ 2) ∧
      ∑' i, ‖inner ℂ (hermiteLp hh i) f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  ⟨(hermiteLp_orthonormal hh).inner_products_summable f,
   (hermiteLp_orthonormal hh).tsum_inner_products_le f⟩

#print axioms hermiteLp_orthonormal
#print axioms hermite_bessel
#print axioms hermite_orthonormal
#print axioms hermite_memLp
#print axioms wigner_bound

end Wigner.Fock
