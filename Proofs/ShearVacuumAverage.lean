module
public import ShearVacuumModulation
public import SqueezeChirp
@[expose] public section
/-! Gaussian probability averages giving the quadratic damping factors. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory FixedCount
open scoped Real
variable {d : ℕ} {a : ℝ}

def weight1 (a x : ℝ) : ℝ := (√(π/a⁻¹))⁻¹ * Real.exp (-a⁻¹ * x^2)

def density (a : ℝ) (x : Vec d) : ℝ := ∏ i, weight1 a (x i)

theorem density_pos (ha : 0 < a) (x : Vec d) : 0 ≤ density a x := by
  unfold density weight1
  positivity

theorem density_L1 (ha : 0 < a) : Integrable (density (d:=d) a) volume :=
  Integrable.fintype_prod (fun _ : Fin d =>
    (integrable_exp_neg_mul_sq (inv_pos.mpr ha)).const_mul (√(π/a⁻¹))⁻¹)

theorem density_mass (ha : 0 < a) (d : ℕ) : (∫ x : Vec d, density a x) = 1 := by
  have he : (∫ x, weight1 a x) = 1 := by
    unfold weight1
    rw [integral_const_mul,integral_gaussian,inv_mul_cancel₀ (by positivity)]
  unfold density
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin d => weight1 a)]
  simp [he]

theorem weight_character (ha : 0 < a) (r : ℝ) :
    (∫ x : ℝ, (weight1 a x : ℂ)*exp (2*I*x*r)) = exp (-(a:ℂ)*r^2) := by
  have he (x : ℝ) : (weight1 a x : ℂ)*exp (2*I*x*r) =
      ((√(π/a⁻¹))⁻¹:ℝ)*exp (-((a⁻¹:ℝ):ℂ)*(x:ℂ)^2+(2*I*r)*x) := by
    rw [weight1,ofReal_mul,ofReal_exp,mul_assoc,← exp_add]
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_const_mul,gaussian_linear _ (inv_pos.mpr ha),← mul_assoc,
    ← ofReal_mul,inv_mul_cancel₀ (by positivity),ofReal_one,one_mul]
  congr 1
  push_cast
  rw [mul_pow,mul_pow,I_sq]
  field_simp
  ring

theorem density_character (ha : 0 < a) (p : Vec d) :
    (∫ x, (density a x : ℂ)*phaseCharacter x p) = exp (-(a:ℂ)*∑ i, (p i:ℂ)^2) := by
  unfold density phaseCharacter
  simp_rw [ofReal_prod,exp_sum,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i : Fin d => fun x : ℝ =>
    (weight1 a x : ℂ)*exp (2*I*x*(p i)))]
  simp_rw [weight_character ha,← exp_sum,← Finset.mul_sum]

#print axioms density_mass
#print axioms density_character
end Flandrin.ShearVacuum
