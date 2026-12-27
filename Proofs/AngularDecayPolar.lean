module
public import AngularDecayMatrix
public import AngularDecayContour

@[expose] public section

/-!
Exact angular selection rule for the physical operator. In the order
inner ψₘ (G ψₙ), the Fourier index is n − m, including negative indices.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {w : ℝ × ℝ → ℂ} {M h : ℝ}

theorem cross_polar (h ρ t : ℝ) (n m : ℕ) :
    cross h (Complex.polarCoord.symm (ρ, t)) n m =
      Complex.exp (-(((n : ℤ) - m : ℤ) : ℂ) * t * Complex.I) * cross h ρ n m := by
  have he : Complex.polarCoord.symm (ρ, t) = circleMap 0 1 t * (ρ : ℂ) := by
    simp [circleMap, Complex.exp_mul_I]
    ring
  rw [he, cross_rotation h _ (show ‖circleMap 0 1 t‖ = 1 by simp)]
  congr 1
  rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_sub, Int.cast_natCast]
  congr 1
  ring

private theorem polar_plane {F : ℂ → ℂ} (hf : Measurable F) (hi : Integrable F) :
    (∫ z, F z) = ∫ ρ in Ioi (0 : ℝ), ∫ t in Ioo (-π) π,
      (ρ : ℂ) * F (Complex.polarCoord.symm (ρ, t)) := by
  let H (p : ℝ × ℝ) := p.1 • F (Complex.polarCoord.symm p)
  have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hm : Measurable H := measurable_fst.smul (hf.comp hc.measurable)
  have hj : IntegrableOn H polarCoord.target := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    have hh := (hasFiniteIntegral_iff_norm _).1 hi.hasFiniteIntegral
    rw [← Complex.lintegral_comp_polarCoord_symm] at hh
    refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_) hh
    intro p hp
    have hp' : 0 ≤ p.1 := le_of_lt hp.1
    simp [H, abs_of_nonneg hp', ENNReal.ofReal_mul hp']
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  rw [polarCoord_target, Measure.volume_eq_prod] at hj
  rw [setIntegral_prod H hj]
  simp only [H, Complex.real_smul]

/-- The angular integral with the real polar Jacobian included. -/
def modeDensity (f : ℂ → ℂ) (h : ℝ) (n m : ℕ) (ρ : ℝ) : ℂ :=
  (2 * (π : ℂ) * ρ) * (angularCoeff f ρ ((n : ℤ) - m) * cross h ρ n m)

theorem integral_cross_polar {f : ℂ → ℂ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M)
    (hh : 0 < h) (n m : ℕ) :
    (∫ z : ℂ, f z * cross h z n m) = ∫ ρ in Ioi (0 : ℝ), modeDensity f h n m ρ := by
  have hi := (cross_integrable hh n m).bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall hb)
  rw [polar_plane (F := fun z => f z * cross h z n m) (hf.mul (cross_continuous h n m).measurable) hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ρ _
  have he (t : ℝ) : (ρ : ℂ) * (f (Complex.polarCoord.symm (ρ, t)) *
      cross h (Complex.polarCoord.symm (ρ, t)) n m) =
      ((ρ : ℂ) * cross h ρ n m) *
        (Complex.exp (-(((n : ℤ) - m : ℤ) : ℂ) * t * Complex.I) *
          f (Complex.polarCoord.symm (ρ, t))) := by
    rw [cross_polar]
    ring
  simp only [he, integral_const_mul, modeDensity, angularCoeff]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  simp only [mul_right_comm _ Complex.I]

/-- Actual Hermite matrix entry of the averaged bounded ridge operator. -/
theorem averageOp_angular (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M) (hh : 0 < h)
    (n m : ℕ) :
    inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n)) =
      ∫ ρ in Ioi (0 : ℝ), modeDensity (ridgeAverage w) h n m ρ := by
  rw [averageOp_cross]
  exact integral_cross_polar (ridgeAverage_measurable hw)
    (M := M) (fun z => norm_angular_average_le fun t => hM (t, lineProjection t z)) hh n m

#print axioms cross_polar
#print axioms integral_cross_polar
#print axioms averageOp_angular

end Wigner.Strip.Interior
