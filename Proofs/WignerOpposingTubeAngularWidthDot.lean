module
public import WignerOpposingTubeAngularDampingDot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section


/-! Actual high-frequency angular Gaussian width in the two-energy polar
charts of §6.5. The energy is the exact high Cartesian energy from §6.4,
not a replacement for the original kernel. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped BigOperators
open Set MeasureTheory

def polarX (r:ℝ) : Fin 4→ℝ := ![r,0,0,0]
def polarY (s θ:ℝ) : Fin 4→ℝ := ![s*Real.cos θ,s*Real.sin θ,0,0]
def highPolarEnergy (p r s θ:ℝ) : ℝ :=
    p^2*squareNorm (highP (polarX r) (polarY s θ))+
    squareNorm (highD (polarX r) (polarY s θ))

theorem polar_highP_square (r s θ:ℝ) :
    squareNorm (highP (polarX r) (polarY s θ)) =
      (r-s)^2+2*r*s*(1+Real.cos θ) := by
  simp only [squareNorm,highP,polarX,polarY,Fin.sum_univ_four]
  norm_num
  nlinarith only [congrArg (fun z:ℝ => s^2*z) (Real.cos_sq_add_sin_sq θ)]

theorem one_add_cos_angular_lower {θ:ℝ} (hθ:θ∈Icc 0 (2*Real.pi)) :
    2*(θ-Real.pi)^2/Real.pi^2 ≤ 1+Real.cos θ := by
  let v := (θ-Real.pi)/2
  have hπ := Real.pi_pos
  have hV:|v|≤Real.pi/2 := by
    rw [abs_le]
    dsimp [v]
    constructor <;> linarith [hθ.1,hθ.2]
  have hJ := Real.mul_abs_le_abs_sin hV
  have hJ0:0≤2/Real.pi*|v| := by positivity
  have hsq := pow_le_pow_left₀ hJ0 hJ 2
  rw [mul_pow,sq_abs,sq_abs] at hsq
  have hco:Real.cos (2*v) = -Real.cos θ := by
    have hv:2*v=θ-Real.pi := by dsimp [v]; ring
    rw [hv,Real.cos_sub_pi]
  rw [Real.cos_two_mul] at hco
  have hcos:1+Real.cos θ = 2*(Real.sin v)^2 := by
    nlinarith only [hco,Real.cos_sq_add_sin_sq v]
  have hfactor:(2/Real.pi)^2*v^2=(θ-Real.pi)^2/Real.pi^2 := by
    dsimp [v]
    field_simp
    <;> ring
  rw [hfactor] at hsq
  rw [hcos, mul_div_assoc]
  linarith

theorem high_polar_angular_width {a p r s θ:ℝ} (ha:0<a)
    (hr:a≤r) (hs:a≤s) (hθ:θ∈Icc 0 (2*Real.pi)) :
    (4*a^2/Real.pi^2)*p^2*(θ-Real.pi)^2 ≤ highPolarEnergy p r s θ := by
  have hr0 := ha.le.trans hr
  have hs0 := ha.le.trans hs
  have hprod:a^2≤r*s := by simpa [pow_two] using mul_le_mul hr hs ha.le hr0
  have hangle:=one_add_cos_angular_lower hθ
  have hangle0:0≤2*(θ-Real.pi)^2/Real.pi^2 := by positivity
  have hcos0 := hangle0.trans hangle
  have hm:=mul_le_mul (show 2*a^2≤2*(r*s) by linarith)
    hangle hangle0 (by positivity)
  have hM: (4*a^2/Real.pi^2)*(θ-Real.pi)^2 ≤ (r-s)^2+2*r*s*(1+Real.cos θ) := by
    calc
      (4*a^2/Real.pi^2)*(θ-Real.pi)^2 =
          (2*a^2)*(2*(θ-Real.pi)^2/Real.pi^2) := by ring
      _ ≤ (2*(r*s))*(1+Real.cos θ) := hm
      _ ≤ (r-s)^2+2*r*s*(1+Real.cos θ) := by nlinarith [sq_nonneg (r-s)]
  unfold highPolarEnergy
  rw [polar_highP_square]
  calc
    (4*a^2/Real.pi^2)*p^2*(θ-Real.pi)^2 =
        p^2*((4*a^2/Real.pi^2)*(θ-Real.pi)^2) := by ring
    _ ≤ p^2*((r-s)^2+2*r*s*(1+Real.cos θ)) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg p)
    _ ≤ _ := le_add_of_nonneg_right (squareNorm_nonneg _)

def tubeAngularGaussianWeight (d p θ:ℝ) : ℝ :=
    Real.exp (-d*p^2*(θ-Real.pi)^2)

theorem tube_angular_gaussian_integral {d p:ℝ} (hd:0<d) (hp:0<p) :
    (∫ θ in 0..2*Real.pi,tubeAngularGaussianWeight d p θ) ≤
      Real.sqrt (Real.pi/d)/p := by
  have hb:0<d*p^2 := by positivity
  have hπ:=Real.pi_pos
  have hi:=integrable_exp_neg_mul_sq hb
  have hshift :
      (∫ θ in 0..2*Real.pi,tubeAngularGaussianWeight d p θ) =
        ∫ θ in -Real.pi..Real.pi, Real.exp (-(d*p^2)*θ^2) := by
    calc
      (∫ θ in 0..2*Real.pi,tubeAngularGaussianWeight d p θ) =
        ∫ θ in 0..2*Real.pi,(fun x:ℝ=>Real.exp (-(d*p^2)*x^2)) (θ-Real.pi) := by
          simp only [tubeAngularGaussianWeight,neg_mul]
      _ = _ := by
        simpa only [zero_sub,show 2*Real.pi-Real.pi=Real.pi by ring] using
          (intervalIntegral.integral_comp_sub_right
            (f:=fun x:ℝ=>Real.exp (-(d*p^2)*x^2))
            (a:=0) (b:=2*Real.pi) Real.pi)
  rw [hshift,intervalIntegral.integral_of_le (by linarith)]
  calc
    (∫ θ in Ioc (-Real.pi) Real.pi, Real.exp (-(d*p^2)*θ^2)) ≤
      ∫ θ:ℝ, Real.exp (-(d*p^2)*θ^2) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun θ=> (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi/(d*p^2)) := integral_gaussian _
    _ = Real.sqrt (Real.pi/d)/p := by
      rw [show Real.pi/(d*p^2)=(Real.pi/d)/p^2 by ring,
        Real.sqrt_div (by positivity),Real.sqrt_sq hp.le]

/-- Exact squared angular L²-width for every fixed mixed derivative
whose actual pointwise Gaussian bound has been established. The gain
is p⁻¹, with a constant independent of the phase's critical point. -/
theorem high_polar_gaussian_L2 {a c p r s C:ℝ} (ha:0<a) (hc:0<c) (hp:0<p)
    (hr:a≤r) (hs:a≤s) (hC:0≤C) (k:ℕ) {H:ℝ→ℂ} (hH:Continuous H)
    (hbound:∀ θ∈Icc 0 (2*Real.pi), ‖H θ‖≤ C*p^k*Real.exp (-c*highPolarEnergy p r s θ)) :
    (∫ θ in 0..2*Real.pi,‖H θ‖^2) ≤
      (C*p^k)^2*(Real.sqrt (Real.pi/(2*c*(4*a^2/Real.pi^2)))/p) := by
  let d := 2*c*(4*a^2/Real.pi^2)
  have hd:0<d := by dsimp [d]; positivity
  have hπ := Real.pi_pos
  have hcont:Continuous (tubeAngularGaussianWeight d p) := by
    unfold tubeAngularGaussianWeight
    fun_prop
  have hmono (θ:ℝ) (hθ:θ∈Icc 0 (2*Real.pi)) :
      ‖H θ‖^2 ≤ (C*p^k)^2*tubeAngularGaussianWeight d p θ := by
    have hW:=high_polar_angular_width ha hr hs (p:=p) hθ
    have hA:=pow_le_pow_left₀ (norm_nonneg _) (hbound θ hθ) 2
    rw [mul_pow] at hA
    have hB:(Real.exp (-c*highPolarEnergy p r s θ))^2 ≤
        tubeAngularGaussianWeight d p θ := by
      rw [pow_two,← Real.exp_add]
      unfold tubeAngularGaussianWeight
      apply Real.exp_le_exp.mpr
      have hM:=mul_le_mul_of_nonneg_left hW (show 0≤2*c by positivity)
      dsimp [d]
      calc
        -c*highPolarEnergy p r s θ + -c*highPolarEnergy p r s θ =
            -(2*c)*highPolarEnergy p r s θ := by ring
        _ ≤ -((2*c)*((4*a^2/Real.pi^2)*p^2*(θ-Real.pi)^2)) := by
            rw [neg_mul]; exact neg_le_neg hM
        _ = -(2*c*(4*a^2/Real.pi^2))*p^2*(θ-Real.pi)^2 := by ring
    calc
      ‖H θ‖^2 ≤ (C*p^k)^2*(Real.exp (-c*highPolarEnergy p r s θ))^2 := by
        simpa only [mul_pow] using hA
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have hL:Continuous (fun θ=>‖H θ‖^2) := hH.norm.pow 2
  have hR:Continuous (fun θ=>(C*p^k)^2*tubeAngularGaussianWeight d p θ) :=
    continuous_const.mul hcont
  calc
    (∫ θ in 0..2*Real.pi,‖H θ‖^2) ≤
      ∫ θ in 0..2*Real.pi,(C*p^k)^2*tubeAngularGaussianWeight d p θ :=
        intervalIntegral.integral_mono_on (by linarith) (hL.intervalIntegrable _ _)
          (hR.intervalIntegrable _ _) hmono
    _ = (C*p^k)^2*(∫ θ in 0..2*Real.pi,tubeAngularGaussianWeight d p θ) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (tube_angular_gaussian_integral hd hp) (sq_nonneg _)

/-- Pullback through the actual increasing Morse coordinate. Compact
cutoffs may be outside the Gaussian center; the width bound transfers
without requiring the critical point to be close to π. -/
theorem angular_L2_morse_transfer {a b D B:ℝ} (hab:a≤b) (hD:0≤D)
    {φ J:ℝ→ℝ} {H G:ℝ→ℂ}
    (hφ:∀ θ∈uIcc a b,HasDerivAt φ (J θ) θ)
    (hJ:ContinuousOn J (uIcc a b)) (hH:Continuous H) (hG:Continuous G)
    (hHG:∀ θ∈Icc a b, ‖G (φ θ)‖^2*J θ ≤ D*‖H θ‖^2)
    (hB:(∫ θ in a..b,‖H θ‖^2) ≤ B) :
    (∫ v in φ a..φ b,‖G v‖^2) ≤ D*B := by
  have hsub:=intervalIntegral.integral_comp_mul_deriv
    (a:=a) (b:=b) (g:=fun v=>‖G v‖^2) hφ hJ (hG.norm.pow 2)
  have hφc:ContinuousOn φ (uIcc a b) := fun θ hθ=>(hφ θ hθ).continuousAt.continuousWithinAt
  have hcontG:ContinuousOn (fun θ=>‖G (φ θ)‖^2*J θ) (uIcc a b) :=
    ((hG.norm.pow 2).comp_continuousOn hφc).mul hJ
  rw [← hsub]
  calc
    (∫ θ in a..b, ((fun v=>‖G v‖^2)∘φ) θ*J θ) ≤
        ∫ θ in a..b,D*‖H θ‖^2 :=
      intervalIntegral.integral_mono_on hab hcontG.intervalIntegrable
        ((continuous_const.mul (hH.norm.pow 2)).intervalIntegrable _ _) hHG
    _ = D*(∫ θ in a..b,‖H θ‖^2) := intervalIntegral.integral_const_mul _ _
    _ ≤ D*B := mul_le_mul_of_nonneg_left hB hD

/-- Actual Jacobian-amplitude pullback. The upper width loss is just
the reciprocal lower bound for the chart derivative. -/
theorem angular_L2_morse_jacobian {a b e B:ℝ} (hab:a≤b) (he:0<e)
    {φ J:ℝ→ℝ} {H G:ℝ→ℂ}
    (hφ:∀ θ∈uIcc a b,HasDerivAt φ (J θ) θ)
    (hJ:ContinuousOn J (uIcc a b)) (hH:Continuous H) (hG:Continuous G)
    (hJ0:∀ θ∈Icc a b,e≤J θ)
    (hGJ:∀ θ∈Icc a b,G (φ θ)*(J θ:ℂ)=H θ)
    (hB:(∫ θ in a..b,‖H θ‖^2)≤B) :
    (∫ v in φ a..φ b,‖G v‖^2) ≤ B/e := by
  rw [div_eq_mul_inv,mul_comm]
  apply angular_L2_morse_transfer hab (inv_nonneg.mpr he.le) hφ hJ hH hG _ hB
  intro θ hθ
  have hj:0<J θ:=he.trans_le (hJ0 θ hθ)
  have hnorm:=congrArg norm (hGJ θ hθ)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj] at hnorm
  have h0:=sq_nonneg ‖G (φ θ)‖
  have hmul: e* (‖G (φ θ)‖^2*J θ) ≤
      ‖G (φ θ)‖^2*J θ^2 := by
    calc
      e*(‖G (φ θ)‖^2*J θ) =
        (‖G (φ θ)‖^2*J θ)*e := by ring
      _ ≤ (‖G (φ θ)‖^2*J θ)*J θ :=
        mul_le_mul_of_nonneg_left (hJ0 θ hθ) (mul_nonneg h0 hj.le)
      _ = ‖G (φ θ)‖^2*J θ^2 := by ring
  have hsq:‖G (φ θ)‖^2*J θ^2=‖H θ‖^2 := by rw [← mul_pow,hnorm]
  rw [hsq] at hmul
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ he).mpr (by simpa only [mul_comm] using hmul)

#print axioms angular_L2_morse_jacobian
#print axioms polar_highP_square
#print axioms one_add_cos_angular_lower
#print axioms high_polar_angular_width
#print axioms tube_angular_gaussian_integral
#print axioms high_polar_gaussian_L2
#print axioms angular_L2_morse_transfer
end Wigner.Opposing.Tube
