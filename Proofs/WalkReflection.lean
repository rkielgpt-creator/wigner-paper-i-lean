module
public import WalkTests

@[expose] public section

/-!
# Real walk coefficients and reflection
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 18-30 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real
open scoped ComplexConjugate

theorem walkValue_reflection (k : ℕ) (X S : ℝ) :
    walkValue k X (-S) = walkValue k X S := by
  have he : phase X (-S) = conj (phase X S) := by
    norm_num [phase]
    left; exact (map_ofNat (starRingEnd ℂ) 4).symm
  unfold walkValue
  rw [he, ← map_one (starRingEnd ℂ), ← map_add, ← map_pow, ← map_inv₀, Complex.conj_re]
  simp

theorem walkCoeff_joint (K : Set ℂ) (k : ℕ) :
    walkCoeff K k = ∫ p, walkValue k (geometry k p).1 (geometry k p).2 ∂jointPoints K k := by
  have hm : Measurable (fun z : ℝ × ℝ => walkValue k z.1 z.2) := by
    unfold walkValue phase
    fun_prop
  exact integral_map (continuous_geometry k).measurable.aemeasurable hm.aestronglyMeasurable

theorem geometricTest_coeff_eq {K L : Set ℂ} (h : ∀ k, walkCoeff K k = walkCoeff L k)
    (n : ℕ) : geometricTest (walkLaw K) n = geometricTest (walkLaw L) n := by
  unfold geometricTest
  exact Finset.sum_congr rfl fun k _ => congrArg ((n : ℝ)^k * ·) (h k)

#print axioms walkValue_reflection
#print axioms walkCoeff_joint
#print axioms geometricTest_coeff_eq
end Wigner.Walk
