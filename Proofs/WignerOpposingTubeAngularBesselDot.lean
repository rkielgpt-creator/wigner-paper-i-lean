module
public import WignerOpposingTubeZonalChordDot
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Exact angular Bessel coefficient for the S³ zonal projection.
The half-circle integral is the real cosine form of the complex
integer Fourier coefficient. The integral recurrence follows by
one actual derivative with vanishing endpoint terms. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Complex MeasureTheory intervalIntegral

def angularBessel (n : ℕ) (w : ℂ) : ℂ :=
  (1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,
    Complex.exp (w*(Real.cos θ:ℂ))*(Real.cos ((n:ℝ)*θ):ℂ))

def angularExpCoeff (n : ℕ) (w : ℂ) : ℂ :=
  (2/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,
    Complex.exp (w*(Real.cos θ:ℂ))*(zonalU n (Real.cos θ):ℂ)*
      (Real.sin θ:ℂ)^2)

theorem angularBessel_recurrence (n : ℕ) (w : ℂ) :
    w*(angularBessel n w-angularBessel (n+2) w)=
      2*(n+1:ℂ)*angularBessel (n+1) w := by
  let H := fun θ : ℝ => Complex.exp (w*(Real.cos θ:ℂ))
  let A := fun θ : ℝ => (Real.sin θ:ℂ)*(Real.sin ((n+1:ℝ)*θ):ℂ)
  let B := fun θ : ℝ => (Real.cos ((n+1:ℝ)*θ):ℂ)
  let F := fun θ : ℝ => H θ*(Real.sin ((n+1:ℝ)*θ):ℂ)
  have hH : Continuous H := by unfold H; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hd (θ : ℝ) :
      HasDerivAt F (-w*(H θ*A θ)+(n+1:ℂ)*(H θ*B θ)) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul w).cexp
    have h2 := ((Real.hasDerivAt_sin ((n+1:ℝ)*θ)).comp θ
      ((hasDerivAt_id θ).const_mul (n+1:ℝ))).ofReal_comp
    convert h1.mul h2 using 1
    · rfl
    · unfold H A B
      simp only [Function.comp_apply]
      push_cast
      ring
  have hiA : IntervalIntegrable (fun θ=>H θ*A θ) volume 0 Real.pi :=
    (hH.mul hA).intervalIntegrable 0 Real.pi
  have hiB : IntervalIntegrable (fun θ=>H θ*B θ) volume 0 Real.pi :=
    (hH.mul hB).intervalIntegrable 0 Real.pi
  have hi : IntervalIntegrable
      (fun θ => -w*(H θ*A θ)+(n+1:ℂ)*(H θ*B θ)) volume 0 Real.pi :=
    (hiA.const_mul _).add (hiB.const_mul _)
  have hs : Real.sin ((n+1:ℝ)*Real.pi)=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Real.sin_nat_mul_pi (n+1)
  have hF : F Real.pi-F 0=0 := by unfold F; simp [hs]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) hi
  rw [hF,intervalIntegral.integral_add (hiA.const_mul _) (hiB.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  have hprod (θ : ℝ) :
      2*(H θ*A θ)=H θ*(Real.cos ((n:ℝ)*θ):ℂ)-
      H θ*(Real.cos ((n+2:ℝ)*θ):ℂ) := by
    have ht : 2*Real.sin θ*Real.sin ((n+1:ℝ)*θ)=
        Real.cos ((n:ℝ)*θ)-Real.cos ((n+2:ℝ)*θ) := by
      rw [show (n:ℝ)*θ=(n+1:ℝ)*θ-θ by ring,
        show (n+2:ℝ)*θ=(n+1:ℝ)*θ+θ by ring,Real.cos_sub,Real.cos_add]
      ring
    have hc := congrArg (fun x : ℝ => (x:ℂ)) ht
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hc
    unfold A
    linear_combination H θ*hc
  have hi0 : IntervalIntegrable (fun θ => H θ*(Real.cos ((n:ℝ)*θ):ℂ)) volume 0 Real.pi :=
    (hH.mul (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => H θ*(Real.cos ((n+2:ℝ)*θ):ℂ)) volume 0 Real.pi :=
    (hH.mul (by fun_prop)).intervalIntegrable _ _
  have hj := congrArg (fun f : ℝ→ℂ => ∫ θ in 0..Real.pi,f θ) (funext hprod)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi0 hi2] at hj
  unfold angularBessel
  simp only [Nat.cast_add,Nat.cast_one]
  change w*((1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,H θ*(Real.cos ((n:ℝ)*θ):ℂ))-
    (1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,H θ*(Real.cos ((n+2:ℝ)*θ):ℂ)))=
      2*(n+1:ℂ)*((1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,H θ*B θ))
  linear_combination -2/(Real.pi:ℂ)*hh-w/(Real.pi:ℂ)*hj

theorem angular_exp_coefficient_difference (n : ℕ) (w : ℂ) :
    angularExpCoeff n w=angularBessel n w-angularBessel (n+2) w := by
  let H := fun θ : ℝ => Complex.exp (w*(Real.cos θ:ℂ))
  have hH : Continuous H := by unfold H; fun_prop
  have hfun (θ : ℝ) :
      2*(H θ*(zonalU n (Real.cos θ):ℂ)*(Real.sin θ:ℂ)^2)=
      H θ*(Real.cos ((n:ℝ)*θ):ℂ)-H θ*(Real.cos ((n+2:ℝ)*θ):ℂ) := by
    have hu := zonalU_cos n θ
    have ht : 2*zonalU n (Real.cos θ)*(Real.sin θ)^2=
        Real.cos ((n:ℝ)*θ)-Real.cos ((n+2:ℝ)*θ) := by
      rw [show 2*zonalU n (Real.cos θ)*(Real.sin θ)^2=
          2*(zonalU n (Real.cos θ)*Real.sin θ)*Real.sin θ by ring,hu,
        show (n:ℝ)*θ=(n+1:ℝ)*θ-θ by ring,
        show (n+2:ℝ)*θ=(n+1:ℝ)*θ+θ by ring,Real.cos_sub,Real.cos_add]
      ring
    have hc := congrArg (fun x : ℝ => (x:ℂ)) ht
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hc
    linear_combination H θ*hc
  have hi0 : IntervalIntegrable (fun θ => H θ*(Real.cos ((n:ℝ)*θ):ℂ)) volume 0 Real.pi :=
    (hH.mul (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => H θ*(Real.cos ((n+2:ℝ)*θ):ℂ)) volume 0 Real.pi :=
    (hH.mul (by fun_prop)).intervalIntegrable _ _
  have hh := congrArg (fun f : ℝ→ℂ => ∫ θ in 0..Real.pi,f θ) (funext hfun)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hi0 hi2] at hh
  unfold angularExpCoeff angularBessel
  simp only [Nat.cast_add]
  change 2/(Real.pi:ℂ)*(∫ θ in 0..Real.pi,H θ*(zonalU n (Real.cos θ):ℂ)*(Real.sin θ:ℂ)^2)=
    (1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,H θ*(Real.cos ((n:ℝ)*θ):ℂ))-
      (1/(Real.pi:ℂ))*(∫ θ in 0..Real.pi,H θ*(Real.cos ((n+2:ℝ)*θ):ℂ))
  linear_combination hh/(Real.pi:ℂ)

/-- Literal Bessel factor in the manuscript, after multiplying
the probability-sphere eigenvalue by the actual area 2π² of S³.
The degree n is zero-based, so the Bessel index is n+1. -/
theorem angular_exp_eigenvalue_formula (n : ℕ) {w : ℂ} (hw : w≠0) :
    (2*(Real.pi:ℂ)^2)*(angularExpCoeff n w/(n+1:ℂ))=
      (2*(Real.pi:ℂ))^2*angularBessel (n+1) w/w := by
  have h := angularBessel_recurrence n w
  rw [←angular_exp_coefficient_difference] at h
  have hn : (n+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hw,hn] <;> linear_combination (norm := ring) h

#print axioms angularBessel_recurrence
#print axioms angular_exp_coefficient_difference
#print axioms angular_exp_eigenvalue_formula

end Wigner.Opposing.Tube
