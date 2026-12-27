module
public import ShearVacuumFinite
@[expose] public section
/-! The two summands of each finite central Cauchy factor. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal
open scoped Real
variable {d : ℕ} {R w : ℝ}

def linePhase (R x : ℝ) : ℂ := (2*(π:ℂ))⁻¹ * plusPhase x R
def evenLeg (w : ℝ) : Leg := fun R n _ x => linePhase R x *
  evenRegular (R⁻¹/2/(2*π)) (w/(4*π)) (cutoffScale n)⁻¹ x
def oddLeg (w : ℝ) : Leg := fun R n j x => linePhase R x *
  (-I * partialOdd (R⁻¹/2/(2*π)) (w/(4*π)) (cutoffScale n)⁻¹ j x)

def regularLeg (X : Leg) := ∀ R, 1 ≤ R → ∀ n j, Integrable (X R n j) volume

theorem inside_add (w R : ℝ) (n j : ℕ) :
    inside w R n j = evenLeg w R n j + oddLeg w R n j := by
  funext x
  simp only [Pi.add_apply,inside,stepApprox,evenLeg,oddLeg,linePhase]
  ring

theorem legPhase (R x : ℝ) : ‖linePhase R x‖ = (2*π)⁻¹ := by
  have hz : ‖plusPhase x R‖ = 1 := by simp [plusPhase,norm_exp]
  rw [linePhase,norm_mul,hz,mul_one,norm_inv,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num

theorem linePhase_mul {f : ℝ → ℂ} (R : ℝ) (h : Integrable f volume) :
    Integrable (fun x => linePhase R x * f x) volume := by
  have hc : Continuous (linePhase R) := by unfold linePhase plusPhase; fun_prop
  apply (h.norm.const_mul (2*π)⁻¹).mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards with x
  change ‖linePhase R x * f x‖ ≤ _
  rw [norm_mul,legPhase]

theorem evenLeg_regular (w : ℝ) : regularLeg (evenLeg w) := by
  intro R hR n j
  have hr : 0 < R := by linarith
  exact linePhase_mul R (evenRegular_bound (by positivity : 0 < R⁻¹/2/(2*π)) _ _).1

theorem oddLeg_regular (hw : 0 < w) : regularLeg (oddLeg w) := by
  intro R hR n j
  have hr : 0 < R := by linarith
  exact linePhase_mul R (((partialOdd_L1 (by positivity : 0 < R⁻¹/2/(2*π))
    (by positivity : 0 < w/(4*π)) (cutoffScale n)⁻¹).1 j).const_mul (-I))

theorem evenLeg_mass (hR : 1 ≤ R) (w : ℝ) (n j : ℕ) :
    (∫ x, ‖evenLeg w R n j x‖) ≤ 1 := by
  have hr : 0 < R := by linarith
  simp_rw [evenLeg,norm_mul,legPhase,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (evenRegular_bound
    (by positivity : 0 < R⁻¹/2/(2*π)) _ _).2 (by positivity : 0 ≤ (2*π)⁻¹)).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [Real.pi_pos]

theorem evenLeg_support (hw : 0 < w) {n j : ℕ} {x : ℝ} (h : evenLeg w R n j x ≠ 0) :
    |2*π*x| ≤ w := by
  by_contra! hx
  have he : 2 ≤ |x/(w/(4*π))| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at hx
    rw [abs_div,abs_of_pos (by positivity : 0 < w/(4*π)),le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  exact h (by simp [evenLeg,evenRegular,bump_zero he])

theorem outside_regular (w : ℝ) : regularLeg (outside w) := by
  intro R hR n j
  have hl := outside_limit w R hR n
  obtain ⟨u,hu,hub⟩ := hl.major
  exact hu.mono' (hl.measurable j) (ae_of_all _ (hub j))

#print axioms evenLeg_mass
#print axioms evenLeg_support
#print axioms oddLeg_regular
end Flandrin.InverseCutoff
