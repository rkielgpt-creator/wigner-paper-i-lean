module
public import CarrierModPacket
public import SchwartzSubgraph

@[expose] public section

/-!
The cross Wigner density of two normalized packets of the same width.
A real translation in the Wigner integral takes distinct position centers
to their midpoint, at the cost of a phase of modulus one.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Wigner.Oval Wigner.Fock
open scoped ComplexConjugate SchwartzMap

private theorem flat_midpoint (h x m y n q p : ℝ) :
    wigner 1 (flatGaussian h x m) (flatGaussian h y n) q p =
      oscillation 1 p (x-y) * wigner 1
        (flatGaussian h ((x+y)/2) m) (flatGaussian h ((x+y)/2) n) q p := by
  let H := fun t : ℝ => oscillation 1 p t * flatGaussian h x m (q+t/2) *
    conj (flatGaussian h y n (q-t/2))
  have h1 (t : ℝ) : flatGaussian h x m (q+(t+(x-y))/2) =
      flatGaussian h ((x+y)/2) m (q+t/2) := by
    unfold flatGaussian
    rw [show ((q+(t+(x-y))/2 : ℝ):ℂ)-x =
      ((q+t/2:ℝ):ℂ)-((x+y)/2:ℝ) by push_cast; ring]
  have h2 (t : ℝ) : flatGaussian h y n (q-(t+(x-y))/2) =
      flatGaussian h ((x+y)/2) n (q-t/2) := by
    unfold flatGaussian
    rw [show ((q-(t+(x-y))/2 : ℝ):ℂ)-y =
      ((q-t/2:ℝ):ℂ)-((x+y)/2:ℝ) by push_cast; ring]
  have h3 (t : ℝ) : oscillation 1 p (t+(x-y)) = oscillation 1 p (x-y) * oscillation 1 p t := by
    unfold Wigner.Fock.oscillation
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold wigner
  rw [← integral_add_right_eq_self H (x-y),mul_left_comm (oscillation _ _ _)]
  apply congrArg ((2 * (π:ℂ) * (↑(1:ℝ)))⁻¹ * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold H
  rw [h1,h2,h3]
  ring

/-- The exact translation phase in the convention of the paper. -/
theorem modPacket_midpoint {σ : ℝ} (hσ : 0 < σ) (x m y n q p : ℝ) :
    wignerLp 1 ((modPacket σ x m).toLp 2) ((modPacket σ y n).toLp 2) (Complex.mk q p) =
      oscillation 1 p (x-y) * wignerLp 1
        (centeredCarrier σ ((x+y)/2) (σ^2*m)) (centeredCarrier σ ((x+y)/2) (σ^2*n))
        (Complex.mk q p) := by
  rw [modPacket_toLp,modPacket_toLp]
  simp only [centeredCarrier,dite_eq_left hσ,wignerLp_smul]
  rw [mul_left_comm (oscillation _ _ _),flatGaussianWave_wigner]
  congr 1
  rw [wignerLp]
  refine Eq.trans (wigner_ae 1 _ _ (flatGaussian_memLp (pow_pos hσ 2) x (σ^2*m)).coeFn_toLp
    (flatGaussian_memLp (pow_pos hσ 2) y (σ^2*n)).coeFn_toLp) ?_
  exact flat_midpoint _ _ _ _ _ _ _

set_option maxHeartbeats 1600000 in
private theorem midpoint_density {σ : ℝ} (hσ : 0 < σ) (M x l q p : ℝ) :
    wignerLp 1 (centeredCarrier σ x (σ^2*(l+M))) (centeredCarrier σ x (σ^2*(l-M)))
      (Complex.mk q p) =
    (π:ℂ)⁻¹ * (exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((q-x:ℝ):ℂ)) := by
  have ha : ((√(√(π*σ^2)))⁻¹) * ((√(√(π*σ^2)))⁻¹) = (√(π*σ^2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
  have ht := Complex.ofReal_ne_zero.mpr (show √(π*σ^2) ≠ 0 by positivity)
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [mul_add,mul_sub]
  simp only [centeredCarrier, dite_eq_left hσ]
  rw [wignerLp_smul,Complex.conj_ofReal,← Complex.ofReal_mul,ha,flatGaussianWave_wigner]
  dsimp only
  rw [flatGaussian_wigner (pow_pos hσ 2),Complex.ofReal_exp,mul_assoc (π:ℂ)⁻¹,
    ← Complex.exp_add, ← mul_assoc]
  congr 1
  · rw [Complex.ofReal_inv]
    field_simp
  · congr 1
    push_cast
    field_simp
    ring

/-- In absolute value only the two midpoint coordinates enter. -/
theorem modPacket_wigner_norm {σ : ℝ} (hσ : 0 < σ) (x m y n q p : ℝ) :
    ‖wignerLp 1 ((modPacket σ x m).toLp 2) ((modPacket σ y n).toLp 2) (Complex.mk q p)‖ =
      π⁻¹ * exp (-((q-(x+y)/2)^2/σ^2) - σ^2*(p-(m+n)/2)^2) := by
  have hd := midpoint_density hσ ((m-n)/2) ((x+y)/2) ((m+n)/2) q p
  rw [show (m+n)/2 + (m-n)/2 = m by ring,show (m+n)/2 - (m-n)/2 = n by ring] at hd
  rw [modPacket_midpoint hσ,hd,norm_mul,oscillation_norm,one_mul,norm_mul,norm_mul,norm_inv,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,
    Real.norm_of_nonneg (exp_pos _).le,Complex.norm_exp]
  simp [Complex.mul_re]

#print axioms modPacket_midpoint
#print axioms modPacket_wigner_norm
end Wigner.NegativeCorrection
