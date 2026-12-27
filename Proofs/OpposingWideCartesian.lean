module
public import OpposingWideFrequency

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Set Flandrin.OpposingCutoff Flandrin.OpposingCutoff.Small
open scoped Real

theorem Setup.cartesian {e L c R q K z k : ℝ} (s : Setup e L c R q K)
    (hz : z ∈ Icc (1/2:ℝ) 2) (X Y : Four) :
    Complex.exp (frequency (1/R) (q*z)*(R:ℂ)) *
      Complex.exp (Wigner.Opposing.Tube.exponent (shearB e) (frequency (1/R) (q*z))
        (2+K*q*k) (cartX R X) (cartY R q Y)) =
      Complex.exp 1 * damping (shearB e) ((R*q)⁻¹) K q X Y (z,k) *
        cartWave (shearB e) ((R*q)⁻¹) K (R*q) (farP q (coord X) (coord Y)) (coord Y) (z,k) := by
  have hR := zero_lt_one.trans_le s.scale
  have hq := s.time
  have hz' : z ∈ Icc (3/8:ℝ) 3 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  rw [chart_exponent hR,chart_freq hR,chart_inverse hR hq,damping,exponent_value hz',
    cartWave,wave,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  apply congrArg Complex.exp
  dsimp only [farPhase]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms Setup.cartesian
end Wigner.Opposing.Tube.Wide
