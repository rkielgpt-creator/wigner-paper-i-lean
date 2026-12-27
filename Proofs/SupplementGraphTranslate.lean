module
public import SupplementGraphPool

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {L : Mat d} {U : Lift d}

theorem wave_shift (z w : Params d) (x s : Phase d) (t : ℝ) :
    Complex.exp (exponent z (param s) t) *
      wave (affine z (param s) t) w (x+t • s) =
        Complex.exp (I*(2*(t:ℂ)*omega x s))*wave z w x := by
  rw [wave,wave,mul_left_comm _ (carrier d),mul_left_comm _ (carrier d),
    ←Complex.exp_add,←Complex.exp_add]
  congr 2
  simp only [packetExp,exponent,omega_sum,ofReal_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [affine,param,classicalParam,Function.comp_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,conj_ofReal,conj_I]
  push_cast
  ring_nf
  simp only [I_sq]
  ring

def shiftFreq (L : Mat d) (s x : Phase d) := x ⬝ᵥ ((paperJ d - L) *ᵥ s)

theorem shifted_factor (hl : L.IsSymm) (x s : Phase d) (t : ℝ) :
    phaseFactor L (x+t • s) * Complex.exp (I*(2*(t:ℂ)*omega x s)) =
    Complex.exp (-I*((t:ℂ)^2*(qdot L s s:ℂ))) *
      (Complex.exp ((t:ℂ)*(2*I*shiftFreq L s x)) * phaseFactor L x) := by
  have he : qdot L (x+t • s) (x+t • s) = qdot L x x + 2*t*qdot L x s + t^2*qdot L s s := by
    have hx := qdot_swap L hl.eq x s
    simp only [qdot,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,add_dotProduct,
      smul_dotProduct,dotProduct_smul,smul_eq_mul] at hx ⊢
    rw [hx]
    ring
  rw [phaseFactor,phaseFactor,he,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,
    shiftFreq,Matrix.sub_mulVec,dotProduct_sub,←omega,←qdot]
  congr 1
  push_cast
  ring

def osc (L : Mat d) (s x : Phase d) (t : ℝ) :=
  Complex.exp ((t:ℂ) * (2*I*shiftFreq L s x))

def translated (L : Mat d) (s : Phase d) (z w : Params d) (t : ℝ) :=
  ∫ x, osc L s x t * (phaseFactor L x * wave z w x)

theorem Calibrated.translate (h : Calibrated L U) (z w : Params d) (s : Phase d) (t : ℝ) :
    ⟪packetLp w,U (trail z (param s) t)⟫ =
      (factor L:ℂ) * (Complex.exp (-I*((t:ℂ)^2*(qdot L s s:ℂ))) * translated L s z w t) := by
  rw [trail,map_smul,inner_smul_right,←matrixElement,←h.packet,mul_left_comm,
    element,translated]
  congr 1
  rw [←integral_const_mul,←integral_const_mul,←integral_add_right_eq_self _ (t • s)]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm _ (phaseFactor L _),wave_shift,←mul_assoc,
    shifted_factor h.symmetric,osc]
  ring

#print axioms Calibrated.translate
end Flandrin.Graph
