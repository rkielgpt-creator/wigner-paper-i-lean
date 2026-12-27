module
public import PacketSpace
public import Mehler

@[expose] public section
namespace Flandrin
open MeasureTheory Complex
open scoped ComplexConjugate BigOperators
noncomputable section
theorem vacuum_wigner_one (q p:ℝ) :
    wigner1 (hermitePacket 0) (hermitePacket 0) q p =
      (Real.sqrt Real.pi:ℂ)/Real.pi * (Real.exp (-(q^2+p^2)):ℂ) := by
  rw [wigner1_packets]
  have h : (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ))=(Real.sqrt Real.pi:ℂ)/Real.pi := by
    rw [neg_neg,show (Real.pi:ℂ)/(1/4:ℂ)=((4*Real.pi:ℝ):ℂ) by push_cast; ring,
      real_half_power (mul_nonneg (by norm_num) Real.pi_pos.le),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
    push_cast; ring
  rw [h,Complex.ofReal_exp]; congr 2; push_cast; simp; ring
theorem vacuum_wigner_gaussian {d:ℕ} (q p:Fin d→ℝ) :
    wignerN (packetVec (0:Fin d→ℂ)) (packetVec 0) q p=
      ((Real.sqrt Real.pi:ℂ)/Real.pi)^d*(Real.exp (-(∑i:Fin d,((q i)^2+(p i)^2))):ℂ) := by
  unfold packetVec; rw [wignerN_product]
  simp only [Pi.zero_apply,vacuum_wigner_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
  rw [←Complex.ofReal_prod,←Real.exp_sum]; simp only [Finset.sum_neg_distrib]
#print axioms vacuum_wigner_gaussian
end
end Flandrin
