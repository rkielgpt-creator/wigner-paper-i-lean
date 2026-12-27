module
public import Lap
public import Axis
public import ExpVector
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
noncomputable section
theorem radial_axis_integrable (k : ℕ) (a : ℝ) (ha : 0<a) : Integrable (radial k a) posAxis := by
  apply Integrable.of_integral_ne_zero
  have H := laplace_radial k a 0 ha (by simpa using ha)
  simpa [posAxis, ha.ne', mul_one] using (show (∫ u in Ioi (0:ℝ), Real.exp (-(0*u))*radial k a u) ≠ 0 by 
    rw [H]; simp [ha.ne'])
def radiiAxis (d : ℕ) := Measure.pi (fun _ : Fin d => posAxis)
def modeWeight {d : ℕ} (k : Fin d → ℕ) (a x : Fin d → ℝ) := ∏ i,radial (k i) (a i) (x i)
def modeCDF {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (R : ℝ) :=
  ∫ x in {x : Fin d → ℝ | ∑ i,x i ≤ R}, modeWeight k a x ∂radiiAxis d
theorem mode_integrable {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (ha : ∀ i,0<a i) :
    Integrable (modeWeight k a) (radiiAxis d) := by
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  exact Integrable.fintype_prod (fun i => radial_axis_integrable (k i) (a i) (ha i))
theorem mode_tilt {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0<a i)
    (s : ℝ) (hs : 0≤s) :
    (∫ x, Real.exp (-s * ∑ i, x i) * modeWeight k a x ∂radiiAxis d) =
      ∏ i, ((a i)/(a i+s) * ((a i-s)/(a i+s))^(k i)) := by
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  have he (x : Fin d → ℝ) : Real.exp (-s* ∑ i,x i) * modeWeight k a x =
      ∏ i, (Real.exp (-(s*x i))*radial (k i) (a i) (x i)) := by
    unfold modeWeight
    rw [Finset.prod_mul_distrib,←Real.exp_sum]
    congr 2; simp [Finset.mul_sum]
  simp_rw [he]
  unfold radiiAxis
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin d => posAxis) (fun (i : Fin d) (u : ℝ) => Real.exp (-(s*u))*radial (k i) (a i) u)]
  apply Finset.prod_congr rfl
  intro i _
  exact laplace_radial (k i) (a i) s (ha i) (add_pos_of_pos_of_nonneg (ha i) hs)
#print axioms mode_integrable
#print axioms mode_tilt
end
end Flandrin
