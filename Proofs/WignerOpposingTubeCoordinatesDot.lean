module
public import WignerOpposingTubeScalarDot

@[expose] public section


/-! Literal Gaussian surface coefficients, real damping and angular
detuning for the supplement's opposing-shear tube. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex
open scoped BigOperators

def uMinus (t : ℝ) : ℝ := 1-t/2
def uPlus (t : ℝ) : ℝ := 1+t/2

def coeffA (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  s/4 + ((uMinus t ^ 2 / (4*b):ℝ):ℂ)*s⁻¹
def coeffB (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  s/4 + ((uPlus t ^ 2 / (4*b):ℝ):ℂ)*s⁻¹
def coeffC (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  -s/2 + ((uMinus t*uPlus t/(2*b):ℝ):ℂ)*s⁻¹

theorem coeffA_formula (b : ℝ) (s : ℂ) (t : ℝ) :
    coeffA b s t = s/4 + ((uMinus t:ℝ):ℂ)^2/(4*(b:ℂ)*s) := by
  unfold coeffA
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem coeffB_formula (b : ℝ) (s : ℂ) (t : ℝ) :
    coeffB b s t = s/4 + ((uPlus t:ℝ):ℂ)^2/(4*(b:ℂ)*s) := by
  unfold coeffB
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem coeffC_formula (b : ℝ) (s : ℂ) (t : ℝ) :
    coeffC b s t = -s/2 + ((uMinus t:ℝ):ℂ)*((uPlus t:ℝ):ℂ)/(2*(b:ℂ)*s) := by
  unfold coeffC
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem freq_re (σ τ : ℝ) : (frequency σ τ).re = σ := by
  simp [frequency,Complex.mul_re]

private theorem freq_im (σ τ : ℝ) : (frequency σ τ).im = τ := by
  simp [frequency,Complex.mul_im]

private theorem frequency_normSq (σ τ : ℝ) :
    Complex.normSq (frequency σ τ) = σ^2+τ^2 := by
  rw [Complex.normSq_apply,freq_re,freq_im]
  ring

theorem coeffA_re (b σ τ t : ℝ) :
    (coeffA b (frequency σ τ) t).re =
      σ/4 + uMinus t^2/(4*b)*(σ/(σ^2+τ^2)) := by
  unfold coeffA
  simp only [Complex.add_re,Complex.div_re,Complex.mul_re,Complex.inv_re,
    frequency_normSq,freq_re,freq_im,Complex.ofReal_re,Complex.ofReal_im]
  norm_num <;> ring

theorem coeffB_re (b σ τ t : ℝ) :
    (coeffB b (frequency σ τ) t).re =
      σ/4 + uPlus t^2/(4*b)*(σ/(σ^2+τ^2)) := by
  unfold coeffB
  simp only [Complex.add_re,Complex.div_re,Complex.mul_re,Complex.inv_re,
    frequency_normSq,freq_re,freq_im,Complex.ofReal_re,Complex.ofReal_im]
  norm_num <;> ring

theorem coeffC_re (b σ τ t : ℝ) :
    (coeffC b (frequency σ τ) t).re =
      -σ/2 + uMinus t*uPlus t/(2*b)*(σ/(σ^2+τ^2)) := by
  unfold coeffC
  simp only [Complex.add_re,Complex.div_re,Complex.mul_re,Complex.inv_re,
    frequency_normSq,Complex.neg_re,Complex.neg_im,freq_re,freq_im,
    Complex.ofReal_re,Complex.ofReal_im]
  norm_num <;> ring

def squareNorm (x : Fin 4 → ℝ) : ℝ := ∑ i, x i ^ 2
def scalarProd (x y : Fin 4 → ℝ) : ℝ := ∑ i, x i*y i

def exponent (b : ℝ) (s : ℂ) (t : ℝ) (x y : Fin 4 → ℝ) : ℂ :=
  -coeffA b s t*(squareNorm x:ℂ)-coeffB b s t*(squareNorm y:ℂ)+
    coeffC b s t*(scalarProd x y:ℂ)

def gaussianKernel (b : ℝ) (s : ℂ) (t : ℝ) (x y : Fin 4 → ℝ) : ℂ :=
  (4*(Real.pi:ℂ)*(b:ℂ)*s)^(-2:ℤ)*Complex.exp (exponent b s t x y)

theorem squareNorm_nonneg (x : Fin 4 → ℝ) : 0 ≤ squareNorm x := by
  unfold squareNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem squareNorm_mix (a c : ℝ) (x y : Fin 4 → ℝ) :
    squareNorm (fun i => a*x i+c*y i) =
      a^2*squareNorm x+c^2*squareNorm y+2*a*c*scalarProd x y := by
  unfold squareNorm scalarProd
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact real quadratic damping (6.2), with the actual four-dimensional
Cartesian kernel and no radial approximation. -/
theorem damping_eq (b σ τ t : ℝ) (x y : Fin 4 → ℝ) :
    -(exponent b (frequency σ τ) t x y).re =
      σ/4*squareNorm (fun i => x i+y i) +
        σ/(4*b*(σ^2+τ^2))*squareNorm (fun i => uMinus t*x i-uPlus t*y i) := by
  unfold exponent
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    coeffA_re,coeffB_re,coeffC_re]
  rw [show (fun i : Fin 4 => x i+y i) = (fun i => 1*x i+1*y i) by funext i; ring,
      show (fun i : Fin 4 => uMinus t*x i-uPlus t*y i) =
        (fun i => uMinus t*x i+(-uPlus t)*y i) by funext i; ring,
      squareNorm_mix,squareNorm_mix]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem damping_nonneg {b σ τ t : ℝ} (hb : 0 < b) (hσ : 0 ≤ σ)
    (x y : Fin 4 → ℝ) : 0 ≤ -(exponent b (frequency σ τ) t x y).re := by
  rw [damping_eq]
  exact add_nonneg
    (mul_nonneg (by positivity) (squareNorm_nonneg _))
    (mul_nonneg (by positivity) (squareNorm_nonneg _))

def gamma (b τ t : ℝ) : ℝ := (t^2/4-1-b*τ^2)/(2*b*τ)

def alpha (b τ t : ℝ) : ℝ := (t-2)/(4*b*τ)-gamma b τ t/2

def beta (b τ t : ℝ) : ℝ := -(t+2)/(4*b*τ)-gamma b τ t/2

theorem gamma_identity {b τ t : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0) :
    t^2/4 = 1+b*τ^2+2*b*τ*gamma b τ t := by
  unfold gamma
  field_simp
  <;> ring

theorem gamma_center {b τ t : ℝ} (hb : 0 < b) (hτ : 0 < τ) (ht : 0 ≤ t) :
    t = 2*Real.sqrt (1+b*τ^2+2*b*τ*gamma b τ t) := by
  rw [← gamma_identity hb.ne' hτ.ne', show t^2/4=(t/2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  ring

theorem angular_detuning_exact {b τ t : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    (t-center b τ)*(t+center b τ) = 8*b*τ*gamma b τ t := by
  have hc := center_sq (τ:=τ) hb.le
  have hg := gamma_identity (t:=t) hb.ne' hτ.ne'
  nlinarith only [hc,hg]

/-- The three undamped coefficients are exactly those of (6.5). -/
theorem undamped_coefficients {b τ : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0) (t : ℝ) :
    coeffA b (frequency 0 τ) t = (alpha b τ t:ℂ)*Complex.I ∧
    coeffB b (frequency 0 τ) t = (beta b τ t:ℂ)*Complex.I ∧
    coeffC b (frequency 0 τ) t = (gamma b τ t:ℂ)*Complex.I := by
  have hn : τ^2 ≠ 0 := pow_ne_zero _ hτ
  constructor
  · apply Complex.ext <;>
      simp [coeffA,frequency,uMinus,alpha,gamma,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.inv_re,Complex.inv_im,
        Complex.normSq_apply,pow_two] <;> field_simp [hb,hτ,hn] <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,pow_two,hb,hτ] <;> ring
  constructor
  · apply Complex.ext <;>
      simp [coeffB,frequency,uPlus,beta,gamma,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.inv_re,Complex.inv_im,
        Complex.normSq_apply,pow_two] <;> field_simp [hb,hτ,hn] <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,pow_two,hb,hτ] <;> ring
  · apply Complex.ext <;>
      simp [coeffC,frequency,uMinus,uPlus,gamma,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.inv_re,Complex.inv_im,
        Complex.normSq_apply,pow_two] <;> field_simp [hb,hτ,hn] <;>
      simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,pow_two,hb,hτ] <;> ring

theorem mixed_detuning_exact {b σ τ : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0)
    (t : ℝ) :
    coeffC b (frequency σ τ) t =
      -((σ:ℂ)^2+2*Complex.I*(σ:ℂ)*(τ:ℂ)+2*(τ:ℂ)*(gamma b τ t:ℂ))/
        (2*frequency σ τ) := by
  have hs : frequency σ τ ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    rw [freq_im,Complex.zero_im] at hi
    exact hτ hi
  have hbc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have htc : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hg := congrArg (fun x : ℝ => (x:ℂ)) (gamma_identity (t:=t) hb hτ)
  push_cast at hg
  have hn : (1-(t:ℂ)^2/4)/(b:ℂ) =
      -(τ:ℂ)^2-2*(τ:ℂ)*(gamma b τ t:ℂ) := by
    apply (div_eq_iff hbc).mpr
    linear_combination -hg
  have hh : coeffC b (frequency σ τ) t*(2*frequency σ τ) =
      -(frequency σ τ)^2 + (1-(t:ℂ)^2/4)/(b:ℂ) := by
    rw [coeffC_formula]
    unfold uMinus uPlus
    push_cast
    field_simp [hs,hbc] <;> ring
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs),hh,hn]
  unfold frequency
  rw [show ((σ:ℂ)+(τ:ℂ)*Complex.I)^2 =
      (σ:ℂ)^2+2*(σ:ℂ)*(τ:ℂ)*Complex.I+(τ:ℂ)^2*Complex.I^2 by ring,
      Complex.I_sq]
  ring

#print axioms damping_eq
#print axioms undamped_coefficients
#print axioms angular_detuning_exact
#print axioms mixed_detuning_exact

end Wigner.Opposing.Tube
