module
public import OpposingLowActualEndpoint

@[expose] public section

/-! A bound on the coupled angular exponential that retains the
damping of the original Cartesian Gaussian at every harmonic order. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open scoped Real

variable {b σ U V : ℝ}

theorem retained_radial_contraction (hb : 0 < b) (hσ : 0 ≤ σ) (τ t : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (ℓ : ℕ) :
    ‖retainedRadialGaussian b σ τ t 1 U V ℓ‖ ≤ Real.pi^2 * √U * √V := by
  let s := frequency σ τ
  let D := -coeffA b s t*(U:ℂ) - coeffB b s t*(V:ℂ)
  let w := coeffC b s t*(√U:ℂ)*(√V:ℂ)
  have hd : 0 < ‖Complex.exp D‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hk : ‖angularExponentialKernel w‖ ≤ ‖Complex.exp D‖⁻¹ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro p
    let x := WithLp.ofLp (tubeEuclideanCoordinates (√U • (p.1:TubeE4)))
    let y := WithLp.ofLp (tubeEuclideanCoordinates (√V • (p.2:TubeE4)))
    have hnorm (z : Fin 4 → ℝ) : squareNorm z = ‖tubeCartesian z‖^2 := by
      rw [← real_inner_self_eq_norm_sq,tubeCartesian_inner]
      simp only [squareNorm,sq]
    have hx : squareNorm x = U := by
      rw [hnorm]
      simp only [x,tubeCartesian,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg U),mem_sphere_zero_iff_norm.mp p.1.property,
        mul_one,Real.sq_sqrt hU]
    have hy : squareNorm y = V := by
      rw [hnorm]
      simp only [y,tubeCartesian,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg V),mem_sphere_zero_iff_norm.mp p.2.property,
        mul_one,Real.sq_sqrt hV]
    have hxy : scalarProd x y = √V * (√U * inner ℝ (p.1:TubeE4) (p.2:TubeE4)) := by
      rw [scalarProd,← tubeCartesian_inner]
      simp only [x,y,tubeCartesian,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply,real_inner_smul_left,
        real_inner_smul_right]
    change ‖Complex.exp (w * (inner ℝ (p.1:TubeE4) (p.2:TubeE4):ℂ))‖ ≤ _
    rw [← one_div,le_div_iff₀ hd,← norm_mul,← Complex.exp_add,Complex.norm_exp,
      Real.exp_le_one_iff]
    have he : w * (inner ℝ (p.1:TubeE4) (p.2:TubeE4):ℂ) + D = exponent b s t x y := by
      rw [exponent,hx,hy,hxy]
      unfold D w
      push_cast
      ring
    rw [he]
    exact neg_nonneg.mp (damping_nonneg hb hσ x y)
  have he := (angularExponentialEigenvalue_lower ℓ w).trans
    ((angularKernelOp_norm tubeSphereProb (angularExponentialKernel w)).trans hk)
  have hde : ‖Complex.exp D‖ * ‖angularExponentialEigenvalue ℓ w‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left he hd.le).trans_eq (mul_inv_cancel₀ hd.ne')
  simp only [retainedRadialGaussian,Complex.ofReal_one,one_mul,one_pow]
  change ‖Complex.exp D * ((Real.pi:ℂ)^2 * (√U:ℂ) * (√V:ℂ) *
    angularExponentialEigenvalue ℓ w)‖ ≤ _
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hde

end Wigner.Opposing.Tube
