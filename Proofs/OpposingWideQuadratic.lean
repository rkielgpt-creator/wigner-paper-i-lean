module
public import OpposingWideChart
public import OpposingWideGaussian

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set Flandrin.OpposingCutoff Flandrin.OpposingCutoff.Small
open scoped Real

theorem original_exponent (b : ℝ) (s : ℂ) (t : ℝ) (x y : Fin 4 → ℝ) :
    Wigner.Opposing.Tube.exponent b s t x y =
      -(s/4)*(squareNorm (fun i => x i+y i):ℂ) -
        s⁻¹/(4*(b:ℂ))*(squareNorm (fun i => uMinus t*x i-uPlus t*y i):ℂ) := by
  unfold Wigner.Opposing.Tube.exponent coeffA coeffB coeffC
  rw [show (fun i : Fin 4 => x i+y i) = (fun i => 1*x i+1*y i) by funext i; ring,
      show (fun i : Fin 4 => uMinus t*x i-uPlus t*y i) =
        (fun i => uMinus t*x i+(-uPlus t)*y i) by funext i; ring,
      squareNorm_mix,squareNorm_mix]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem chart_exponent {R : ℝ} (hR : 0 < R) (b q K k : ℝ) (s : ℂ) (X Y : Four) :
    let P := farP q (coord X) (coord Y)
    Wigner.Opposing.Tube.exponent b s (2+K*q*k) (cartX R X) (cartY R q Y) =
      -(s*R/4)*(squareNorm P:ℂ) -
        (s⁻¹*(R*q^2:ℝ))/(4*(b:ℂ))*(squareNorm (farB K k P (coord Y)):ℂ) := by
  intro P
  have h₁ : (fun i => cartX R X i+cartY R q Y i) = (fun i => √R*P i) := by
    funext i
    unfold P farP cartX cartY
    ring
  have h₂ : (fun i => uMinus (2+K*q*k)*cartX R X i-uPlus (2+K*q*k)*cartY R q Y i) =
      (fun i => (-(q*√R))*farB K k P (coord Y) i) := by
    funext i
    unfold P farB farP cartX cartY uMinus uPlus
    ring
  rw [original_exponent,h₁,h₂,squareNorm_scale,squareNorm_scale,neg_sq,mul_pow,Real.sq_sqrt hR.le]
  push_cast
  ring

#print axioms original_exponent
#print axioms chart_exponent
end Wigner.Opposing.Tube.Wide
