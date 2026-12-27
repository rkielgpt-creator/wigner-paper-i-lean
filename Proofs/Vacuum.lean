module
public import WignerN
public import Overlap
public import RadialMap

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
/-- The positive-real half power in the Wigner Gaussian normalizer is the
ordinary positive square root (not a sign choice). -/
theorem real_half_power {r : ℝ} (h : 0 ≤ r) :
    (r:ℂ) ^ (1/2:ℂ) = (Real.sqrt r:ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow h]
  push_cast
  rfl
/-- Actual Wigner density per unit Hilbert mass of the oscillator ground packet;
the angular-frequency convention gives exactly pi inverse. -/
theorem vacuum_wigner_relative (q p : ℝ) :
    wigner1 (hermitePacket 0) (hermitePacket 0) q p =
      (∫ x, hermitePacket 0 x*conj (hermitePacket 0 x)) *
      ((Real.exp (-(q^2+p^2))/Real.pi : ℝ):ℂ) := by
  rw [wigner1_packets,packets_overlap]
  simp only [map_zero,mul_zero,zero_mul,add_zero,sub_zero,Complex.exp_zero,mul_one,neg_neg]
  have hc : (Real.pi:ℂ)/(1/4:ℂ)=((4*Real.pi:ℝ):ℂ) := by push_cast; ring
  rw [hc, real_half_power (mul_nonneg (by norm_num) Real.pi_pos.le),real_half_power Real.pi_pos.le,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
  push_cast
  rw [show -(q:ℂ)^2-(p:ℂ)^2 = -((q:ℂ)^2+(p:ℂ)^2) by ring]
  ring
/-- Exact radial change of variables for arbitrary measurable test kernels. -/
theorem integrate_complex_square (F : ℝ → ℂ) (hF : Measurable F) :
    (∫ z : ℂ, F (‖z‖^2)) = (Real.pi:ℂ) * ∫ u in Ioi (0:ℝ), F u := by
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) volume) hF.aestronglyMeasurable,
    complex_radius_axis, integral_smul_measure]
  simp [posAxis,Complex.real_smul]
#print axioms vacuum_wigner_relative
#print axioms integrate_complex_square
end
end Flandrin
