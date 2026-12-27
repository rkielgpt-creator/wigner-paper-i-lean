module
public import PhysicalCut
public import FixedCountScalar

@[expose] public section

/-! The complex Gaussian generating function in the fixed-count proof.
The original packets have squared vacuum norm √π and parameters u/√2, w/√2
in terms of the normalized generating functions in the article. -/
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section

def cayley (s : ℝ) : ℂ := (1 + s * I)/(1 - s * I)

theorem den_ne_zero (s : ℝ) : 1 - s * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem packet_oscillation (s : ℝ) (z w : ℂ) :
    (∫ q : ℝ, ∫ p : ℝ, Complex.exp (↑s * ((q:ℂ)^2+(p:ℂ)^2) * I) *
        wigner1 (hermitePacket z) (hermitePacket w) q p) =
      (Real.sqrt Real.pi:ℂ)/(1-s*I) * Complex.exp (2*z*conj w*cayley s) := by
  let k : ℂ := 1 - s * I
  have hkc : k ≠ 0 := den_ne_zero s
  let B : ℂ := 2*(z+conj w)
  let D : ℂ := 2*I*(conj w-z)
  let C : ℂ := (Real.sqrt Real.pi:ℂ)/Real.pi
  have hnorm : (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)) = C := by
    rw [neg_neg, show (Real.pi:ℂ)/(1/4:ℂ)=((4*Real.pi:ℝ):ℂ) by push_cast; ring,
      real_half_power (mul_nonneg (by norm_num) Real.pi_pos.le),
      Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
    dsimp [C]; push_cast; ring
  let G (b:ℂ) (v:ℝ) := Complex.exp (-k*(v:ℂ)^2+b*v)
  have he (q p:ℝ) : Complex.exp (↑s * ((q:ℂ)^2+(p:ℂ)^2) * I)*wigner1 (hermitePacket z) (hermitePacket w) q p =
      (C*Complex.exp (-2*z*conj w)*G B q)*G D p := by
    rw [wigner1_packets,hnorm]
    unfold G
    rw [show ∀ X Y:ℂ, X*(C*Y)=C*(X*Y) by intro X Y; ring, mul_assoc (C*_),mul_assoc C]
    congr 1
    simp_rw [← Complex.exp_add]
    congr 1; dsimp [B,D,k]; ring
  let a := ((Real.pi:ℂ)/k)^(1/2:ℂ)
  have hG (b:ℂ) : (∫ q, G b q) = a * Complex.exp (b^2/(4*k)) := by
    have hneg : (-k).re < 0 := by simp [k]
    have H := integral_cexp_quadratic (b:=-k) hneg b 0
    simp only [add_zero,neg_neg,zero_sub] at H
    unfold G
    rw [H]
    unfold a
    congr 2
    field_simp
  simp_rw [he,integral_const_mul]
  rw [integral_mul_const,integral_const_mul,hG,hG]
  have hsq : a*a = (Real.pi:ℂ)/k := by
    rw [← sq]
    unfold a
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hex : -2*z*conj w+B^2/(4*k)+D^2/(4*k) = 2*z*conj w*cayley s := by
    dsimp [B,D,cayley]
    change _ = 2*z*conj w*((1+s*I)/k)
    field_simp [hkc]
    dsimp [k]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [←hex, Complex.exp_add,Complex.exp_add]
  dsimp [C]
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ∀ (a b c d e:ℂ), a*b*(c*d)*(c*e) = (a*(c*c))*(b*d*e) by intros; ring, hsq]
  change _ = (Real.sqrt Real.pi:ℂ)/k * _
  field_simp [hkc,hpi]

#print axioms packet_oscillation
end
end Flandrin.FixedCount.Oscillator
