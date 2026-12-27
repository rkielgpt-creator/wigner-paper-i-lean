module
public import OpposingExtKernel

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

def exteriorCost (c : ℝ) := (Nat.factorial 6:ℝ)*(2/c)^6*Real.exp (c/2)

theorem exterior_absorb {c : ℝ} (hc : 0 < c) (X Y : Four) :
    Real.exp (-c*(‖X‖^2+‖Y‖^2)) ≤ exteriorCost c * wideDecay X * wideDecay Y := by
  have hh := polynomial_gaussian_absorption 6 hc (add_nonneg (sq_nonneg ‖X‖) (sq_nonneg ‖Y‖))
  have hh' := hh.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
  have h : (1+‖X‖^2)^3*(1+‖Y‖^2)^3 ≤ (1+(‖X‖^2+‖Y‖^2))^6 := by
    rw [show 6 = 3+3 by rfl,pow_add]
    gcongr <;> linarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]
  unfold wideDecay
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans hh'

def exteriorRate (b : ℝ) := 1/(4*b*((2+8*b)^2+(8*b)^2+3^2+1))

theorem exterior_damped {b M q z t : ℝ} (hb : 1 ≤ b) (hM : 0 < M) (hq : 0 < q)
    (hq' : q ≤ 1) (hMq : 1 ≤ M*q) (hz : z ∈ Icc (1/2:ℝ) 2) (ht : 0 < t)
    (hg : |gamma b (q*z) t| ≤ 1) (X Y : Four) :
    ‖damped b M q z t Y X‖ ≤ exteriorCost (exteriorRate b) * wideDecay X * wideDecay Y := by
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 < exteriorRate b := by unfold exteriorRate; positivity
  have hσ : 1/M ≤ q := (div_le_iff₀ hM).mpr (by rwa [mul_comm])
  have h := low_actual_normalized_gaussian hb hM hσ hq hq' (by linarith [hz.1] : 0 < z)
    hz.2 rfl ht.le hg (coord X) (coord Y)
  rw [coord_square,coord_square] at h
  rw [damped,Complex.norm_exp,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (exterior_absorb hc X Y)
  rw [exteriorRate,neg_mul,div_mul_eq_mul_div,one_mul,le_neg,div_le_iff₀ (by positivity),mul_comm (-_)]
  exact h

#print axioms exterior_absorb
#print axioms exterior_damped
end Flandrin.OpposingShell
