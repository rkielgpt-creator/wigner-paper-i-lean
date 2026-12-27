module
public import ShearVacuumMask
public import LocalShiftBump
public import LocalScaleSplit
public import Mathlib.Probability.Distributions.Cauchy
@[expose] public section
/-! Even and odd Cauchy weights and a smooth dyadic partition. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory ProbabilityTheory Complex Wigner.SupplementPV
open scoped Real NNReal ContDiff
variable {a δ : ℝ}

def evenPart (a x : ℝ) := a / (a^2 + x^2)
def oddPart (a x : ℝ) := x / (a^2 + x^2)

theorem cauchy_parts (ha : 0 < a) (x : ℝ) :
    ((a:ℂ) + I*x)⁻¹ = evenPart a x - I*oddPart a x := by
  have hx : (a:ℂ)+I*x ≠ 0 := by
    intro h
    have h₁ := congrArg Complex.re h
    simp at h₁
    exact ha.ne' h₁
  have hz : (a:ℂ)^2 + (x:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : a^2+x^2 ≠ 0)
  unfold evenPart oddPart
  push_cast
  field_simp
  ring_nf
  simp [I_sq]

theorem evenPart_mass (ha : 0 < a) :
    Integrable (evenPart a) volume ∧ (∫ x, ‖evenPart a x‖) = π := by
  let r : ℝ≥0 := ⟨a,ha.le⟩
  have hr : r ≠ 0 := by exact_mod_cast (show (r:ℝ) ≠ 0 from ha.ne')
  have he : evenPart a = fun x => π * cauchyPDFReal 0 r x := by
    funext x
    simp only [evenPart,cauchyPDFReal_def,sub_zero,show (r:ℝ) = a from rfl]
    field_simp
    ring
  have he₁ (x) : ‖evenPart a x‖ = evenPart a x := by
    rw [Real.norm_eq_abs,abs_of_nonneg]; unfold evenPart; positivity
  simp_rw [he₁,he]
  exact ⟨(integrable_cauchyPDFReal 0 (γ:=r)).const_mul _,by
    rw [integral_const_mul,integral_cauchyPDFReal_eq_one _ hr,mul_one]⟩

def annulus (t : ℝ) := inverseBump t - inverseBump (2*t)

theorem bump_one {t : ℝ} (ht : |t| ≤ 1) : inverseBump t = 1 :=
  inverseBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,inverseBump] using ht)

theorem bump_zero {t : ℝ} (ht : 2 ≤ |t|) : inverseBump t = 0 :=
  inverseBump.zero_of_le_dist (by simpa [Real.dist_eq,inverseBump] using ht)

theorem annulus_small {t : ℝ} (ht : |t| ≤ 1/2) : annulus t = 0 := by
  rw [annulus,bump_one (by linarith : |t| ≤ 1),bump_one,sub_self]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem annulus_large {t : ℝ} (ht : 2 ≤ |t|) : annulus t = 0 := by
  rw [annulus,bump_zero ht,bump_zero,sub_self]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

#print axioms evenPart_mass
#print axioms cauchy_parts
end Flandrin.InverseCutoff
