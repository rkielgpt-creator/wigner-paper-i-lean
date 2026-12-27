module
public import OpposingCenterGaussian

@[expose] public section

/-!
Paper I supplement §6.2. Laplace representation of (1 + s)⁻⁵.
Unit-rate weights t²e⁻ᵗ and t⁴e⁻ᵗ provide all the moments required
for the argument in dimension four.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)
abbrev rays : Measure (ℝ × ℝ) := ray.prod ray

def laplace (n : ℕ) (b t : ℝ) : ℝ := t^n * Real.exp (-(b*t))

theorem laplace_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ t, laplace n b t ∂ray) = (1/b)^(n+1) * n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n:ℝ) + 1 by positivity) hb
  rw [Real.Gamma_nat_eq_factorial,← Nat.cast_add_one] at h
  simp only [Nat.cast_add_one,add_sub_cancel_right,Real.rpow_natCast] at h
  rw [← Nat.cast_add_one,Real.rpow_natCast] at h
  exact h

theorem laplace_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) : Integrable (laplace n b) ray := by
  by_contra hn
  have h := laplace_integral n hb
  rw [integral_undef hn] at h
  have : 0 < (1/b)^(n+1) * n.factorial := by positivity
  exact this.ne h

theorem laplace_two : (∫ t, laplace 2 1 t ∂ray) = 2 := by
  rw [laplace_integral 2 one_pos]
  norm_num [Nat.factorial]

theorem laplace_four : (∫ t, laplace 4 1 t ∂ray) = 24 := by
  rw [laplace_integral 4 one_pos]
  norm_num [Nat.factorial]

theorem laplace_nonneg (n : ℕ) (b : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ laplace n b t := by
  unfold laplace
  positivity

theorem rays_pos : ∀ᵐ p ∂rays, 0 < p.1 ∧ 0 < p.2 := by
  unfold rays ray
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

def weight (p : ℝ × ℝ) := laplace 4 1 p.1 * laplace 4 1 p.2
def small (p : ℝ × ℝ) := laplace 2 1 p.1 * laplace 4 1 p.2

theorem weight_integrable : Integrable weight rays :=
  (laplace_integrable 4 one_pos).mul_prod (laplace_integrable 4 one_pos)

theorem small_integrable : Integrable small rays :=
  (laplace_integrable 2 one_pos).mul_prod (laplace_integrable 4 one_pos)

theorem weight_mass : (∫ p, weight p ∂rays) = 24^2 := by
  unfold weight rays
  rw [integral_prod_mul (laplace 4 1) (laplace 4 1),laplace_four,sq]

theorem small_mass : (∫ p, small p ∂rays) = 2*24 := by
  unfold small rays
  rw [integral_prod_mul (laplace 2 1) (laplace 4 1),laplace_two,laplace_four]

theorem weight_eq (p : ℝ × ℝ) : weight p = p.1^2 * small p := by
  unfold weight small laplace
  ring

theorem weight_nonneg {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : 0 ≤ weight p :=
  mul_nonneg (laplace_nonneg _ _ hp.1) (laplace_nonneg _ _ hp.2)

theorem small_nonneg {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) : 0 ≤ small p :=
  mul_nonneg (laplace_nonneg _ _ hp.1) (laplace_nonneg _ _ hp.2)

theorem split_weight (p : ℝ × ℝ) (r u : ℝ) :
    weight p * Real.exp (-(p.1+r^2*p.2)*u) = laplace 4 (1+u) p.1 * laplace 4 (1+r^2*u) p.2 := by
  unfold weight laplace
  rw [mul_mul_mul_comm,mul_assoc,← Real.exp_add,← Real.exp_add,mul_mul_mul_comm,← Real.exp_add]
  congr 2
  ring

#print axioms laplace_integral
#print axioms rays_pos
#print axioms split_weight
end Flandrin.OpposingCenter
