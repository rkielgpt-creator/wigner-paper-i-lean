module
public import ShearVacuumCauchy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
@[expose] public section
/-! Compactification of the normalized odd Cauchy kernel at both
endpoints. The auxiliary summand in the denominator vanishes wherever
the annular factor is nonzero. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV Set
open scoped Real ContDiff
variable {a δ : ℝ}

def divisor (u t : ℝ) := (1-u)^2 + u^2*t^2 + inverseBump (4*t)

theorem divisor_pos (u t : ℝ) : 0 < divisor u t := by
  have hb : 0 ≤ inverseBump (4*t) := inverseBump.nonneg
  unfold divisor
  by_cases hu : 1-u = 0
  · have hr : u=1 := by linarith
    by_cases ht : t=0
    · rw [ht,mul_zero,bump_one (by norm_num : |(0:ℝ)| ≤ 1)]
      positivity
    · rw [hr]
      positivity
  · positivity

def profile (u v t : ℝ) : ℂ :=
  (annulus t * inverseBump (v*t) * (u^2*t / divisor u t) : ℝ)

theorem profile_smooth :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => profile p.1.1 p.1.2 p.2) := by
  have hi : ContDiff ℝ ∞ (inverseBump : ℝ → ℝ) := inverseBump.contDiff
  have hd : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => p.1.1^2*p.2 / divisor p.1.1 p.2) :=
    ContDiff.div (by fun_prop) (by unfold divisor; fun_prop) (fun _ => (divisor_pos _ _).ne')
  exact ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
    annulus p.2 * inverseBump (p.1.2*p.2) * (p.1.1^2*p.2 / divisor p.1.1 p.2)) from
      ContDiff.mul (by unfold annulus; fun_prop) hd)

theorem profile_support (u v : ℝ) {t : ℝ} (ht : |t| ≤ 1/2 ∨ 2 ≤ |t|) :
    profile u v t = 0 := by
  have h : annulus t = 0 := ht.elim annulus_small annulus_large
  simp [profile,h]

theorem profile_cancel (u v : ℝ) : (∫ t, profile u v t) = 0 := by
  have h (t : ℝ) : profile u v (-t) = -profile u v t := by
    simp [profile,annulus,divisor,inverseBump.neg,neg_div]
  have hi := integral_neg_eq_self (μ:=volume) (profile u v)
  simp_rw [h,integral_neg] at hi
  exact neg_eq_self.mp hi

theorem profile_scale (ha : 0 < a) (hδ : 0 < δ) (v t : ℝ) :
    profile (δ/(δ+a)) v t =
      ((annulus t * inverseBump (v*t) * δ * oddPart a (δ*t) : ℝ) : ℂ) := by
  by_cases ht : |t| ≤ 1/2
  · simp [profile,annulus_small ht]
  have h₀ : inverseBump (4*t) = 0 := by
    apply bump_zero
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  unfold profile oddPart
  rw [divisor,h₀,add_zero]
  congr 1
  have hm : (1 - δ/(δ+a))^2+(δ/(δ+a))^2*t^2 = (a^2+(δ*t)^2)/(δ+a)^2 := by
    field_simp
    ring
  rw [hm]
  field_simp

#print axioms profile_scale
#print axioms profile_cancel
end Flandrin.InverseCutoff
