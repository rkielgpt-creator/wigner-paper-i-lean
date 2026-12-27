module
public import Vacuum

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
/-- Positive exponential damping in the physical sum of the two squared
coordinates turns the true Wigner-packet pairing into the exact Mehler
generating function. The integrals are over actual q and p Lebesgue measure. -/
theorem packet_wigner_tilt (δ : ℝ) (hδ : 0 ≤ δ) (z w : ℂ) :
    (∫ q : ℝ, ∫ p : ℝ, (Real.exp (-(δ*(q^2+p^2))):ℂ) *
        wigner1 (hermitePacket z) (hermitePacket w) q p) =
      (Real.sqrt Real.pi:ℂ)/(1+δ) *
      Complex.exp (2*z*conj w*((1-δ)/(1+δ))) := by
  let k : ℝ := 1+δ
  have hk : 0<k := by dsimp [k]; linarith
  have hkc : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let B : ℂ := 2*(z+conj w)
  let D : ℂ := 2*I*(conj w-z)
  let C : ℂ := (Real.sqrt Real.pi:ℂ)/Real.pi
  have hnorm : (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)) = C := by
    rw [neg_neg, show (Real.pi:ℂ)/(1/4:ℂ)=((4*Real.pi:ℝ):ℂ) by push_cast; ring,
      real_half_power (mul_nonneg (by norm_num) Real.pi_pos.le),
      Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
    dsimp [C]; push_cast; ring
  let G (b:ℂ) (v:ℝ) := Complex.exp (-(k:ℂ)*(v:ℂ)^2+b*v)
  have he (q p:ℝ) : (Real.exp (-(δ*(q^2+p^2))):ℂ)*wigner1 (hermitePacket z) (hermitePacket w) q p =
      (C*Complex.exp (-2*z*conj w)*G B q)*G D p := by
    rw [wigner1_packets,hnorm,Complex.ofReal_exp]
    unfold G
    rw [show ∀ X Y:ℂ, X*(C*Y)=C*(X*Y) by intro X Y; ring, mul_assoc (C*_),mul_assoc C]
    congr 1
    simp_rw [← Complex.exp_add]
    congr 1; dsimp [B,D,k]; push_cast; ring
  have hG (b:ℂ) : (∫ q, G b q) =
      (Real.sqrt (Real.pi/k):ℂ)*Complex.exp (b^2/(4*k)) := by
    have hneg : (-(k:ℂ)).re<0 := by simpa using neg_lt_zero.mpr hk
    have H := integral_cexp_quadratic (b:=-(k:ℂ)) hneg b 0
    simp only [add_zero,neg_neg,zero_sub] at H
    rw [show (Real.pi:ℂ)/(k:ℂ)=((Real.pi/k:ℝ):ℂ) by push_cast; rfl,real_half_power (div_nonneg Real.pi_pos.le hk.le)] at H
    unfold G; rw [H]
    congr 2; field_simp <;> ring
  simp_rw [he,integral_const_mul]
  rw [integral_mul_const,integral_const_mul,hG,hG]
  have hsq : (Real.sqrt (Real.pi/k):ℂ)*(Real.sqrt (Real.pi/k):ℂ) = (Real.pi:ℂ)/k := by
    exact_mod_cast Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hk.le)
  have hkdef : (1:ℂ)+(δ:ℂ) = (k:ℂ) := by dsimp [k]; push_cast; rfl
  have hex : -2*z*conj w+B^2/(4*k)+D^2/(4*k) = 2*z*conj w*((1-δ)/(1+δ)) := by
    dsimp [B,D]; rw [hkdef]
    field_simp [hkc]
    dsimp [k]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [←hex, Complex.exp_add,Complex.exp_add]
  dsimp [C]
  rw [hkdef]
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ∀ (a b c d e:ℂ), a*b*(c*d)*(c*e) = (a*(c*c))*(b*d*e) by intros; ring, hsq]
  field_simp [hkc,hpi]
#print axioms packet_wigner_tilt
end
end Flandrin
