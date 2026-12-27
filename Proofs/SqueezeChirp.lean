module
public import Vacuum

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
noncomputable section
def sqChirp (A B C q p:ℝ) : ℂ := Complex.exp (-(A:ℂ)*(q:ℂ)^2 - (B:ℂ)*(p:ℂ)^2+ I*C*q*p)
theorem gaussian_linear (B:ℝ) (hB:0<B) (v:ℂ) :
  (∫p:ℝ,Complex.exp (-(B:ℂ)*(p:ℂ)^2+v*p))=
   (Real.sqrt (Real.pi/B):ℂ)*Complex.exp (v^2/(4*B)) := by
  have H:=integral_cexp_quadratic (b:=-(B:ℂ)) (by simpa using neg_lt_zero.mpr hB) v 0
  simp only [neg_neg,add_zero,zero_sub] at H
  rw [show (Real.pi:ℂ)/B=((Real.pi/B:ℝ):ℂ) by push_cast;rfl,real_half_power (by positivity)] at H
  rw [H];congr 2;field_simp <;> ring
theorem integral_sqChirp (A B C:ℝ) (hA:0<A) (hB:0<B) :
  (∫q:ℝ,∫p:ℝ,sqChirp A B C q p)=((Real.pi/Real.sqrt (A*B+C^2/4):ℝ):ℂ) := by
  let D:=A+C^2/(4*B)
  have hd:0<D := by dsimp [D];positivity
  have hbcz:(B:ℂ)≠0 := by exact_mod_cast hB.ne'
  have h (q p:ℝ) : sqChirp A B C q p =
    Complex.exp (-(A:ℂ)*q^2)*Complex.exp (-(B:ℂ)*p^2+(I*C*q)*p) := by
    rw [←Complex.exp_add];unfold sqChirp;congr 1;ring
  simp_rw [h,integral_const_mul,gaussian_linear B hB]
  have hh (q:ℝ) : Complex.exp (-(A:ℂ)*q^2)*((Real.sqrt (Real.pi/B):ℂ)*Complex.exp ((I*C*q)^2/(4*B)))=
    (Real.sqrt (Real.pi/B):ℂ)*Complex.exp (-(D:ℂ)*q^2+0*(q:ℂ)) := by
    rw [mul_left_comm,←Complex.exp_add]
    congr 2;dsimp [D];push_cast;field_simp [hbcz];ring_nf;simp [Complex.I_sq]<;>ring
  simp_rw [hh];rw [integral_const_mul,gaussian_linear D hd];simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,Complex.exp_zero,mul_one]
  norm_cast
  rw [←Real.sqrt_mul (by positivity),div_mul_div_comm,Real.sqrt_div (by positivity),Real.sqrt_mul_self Real.pi_pos.le]
  congr 2; dsimp [D];field_simp <;> ring
#print axioms integral_sqChirp
end
end Flandrin