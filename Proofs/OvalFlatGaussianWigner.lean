module
public import PhysicalCross

@[expose] public section

noncomputable section
namespace Wigner.Oval
open Complex MeasureTheory Wigner.Fock
open scoped ComplexConjugate

def flatGaussian (h x m q : ℝ) : ℂ :=
  Complex.exp (-((q : ℂ)-x)^2/(2*(h : ℂ)) + (m : ℂ)*((q : ℂ)-x)*Complex.I/h)

theorem flatGaussian_kernel (h x l d q p y : ℝ) :
    oscillation 1 p y * flatGaussian h x (l+d) (q+y/2) *
      conj (flatGaussian h x (l-d) (q-y/2)) =
    Complex.exp ((-1/(4*(h : ℂ))) * (y : ℂ)^2 +
      (((l : ℂ)/h-p)*Complex.I) * y +
      (-((q : ℂ)-x)^2/h + 2*(d : ℂ)*((q : ℂ)-x)*Complex.I/h)) := by
  unfold flatGaussian Wigner.Fock.oscillation
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp [show conj (2 : ℂ) = 2 by exact map_ofNat (starRingEnd ℂ) 2]
  ring

theorem flatGaussian_wigner {h : ℝ} (hh : 0 < h) (x l d q p : ℝ) :
    wigner 1 (flatGaussian h x (l+d)) (flatGaussian h x (l-d)) q p =
      (2*(Real.pi : ℂ))⁻¹ * (2*(Real.sqrt (Real.pi*h) : ℂ)) *
      Complex.exp (-((q : ℂ)-x)^2/h + 2*(d : ℂ)*((q : ℂ)-x)*Complex.I/h
        - ((l : ℂ)-(h : ℂ)*p)^2/h) := by
  have hn : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hneg : (-1/(4*(h : ℂ))).re < 0 := by
    rw [show -1/(4*(h : ℂ)) = ((-1/(4*h) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hsq : ((((l : ℂ)/h-p)*Complex.I)^2)/(4*(-1/(4*(h : ℂ)))) =
      ((l : ℂ)-(h : ℂ)*p)^2/h := by
    rw [mul_pow, Complex.I_sq]
    field_simp
  unfold wigner
  simp_rw [flatGaussian_kernel]
  rw [integral_cexp_quadratic hneg, packet_mass hh, hsq]
  simp only [ofReal_one, mul_one, mul_assoc]

#print axioms flatGaussian_kernel
#print axioms flatGaussian_wigner

end Wigner.Oval
