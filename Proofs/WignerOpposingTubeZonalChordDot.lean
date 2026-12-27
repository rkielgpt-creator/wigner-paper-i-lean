module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! The exact zonal S³ convolution calculation without invoking an
unformalized spherical harmonic theorem. The disk-coordinate
formula below is a scalar integral identity; its conversion to
the actual normalized S³ Haar measure is a separate obligation. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Wigner.Opposing.Tube
open Polynomial Real MeasureTheory intervalIntegral Set
open Polynomial.Chebyshev

def zonalU (n : ℕ) (u : ℝ) : ℝ := (U ℝ (n:ℤ)).eval u

def zonalT (n : ℤ) (u : ℝ) : ℝ := (T ℝ n).eval u

theorem zonalU_continuous (n : ℕ) : Continuous (zonalU n) := by
  unfold zonalU
  exact continuous_iff_continuousAt.mpr (fun t => ((U ℝ (n:ℤ)).hasDerivAt t).continuousAt)

theorem zonalU_cos (n : ℕ) (θ : ℝ) :
    zonalU n (cos θ)*sin θ=sin ((n+1:ℝ)*θ) := by
  simp [zonalU]

theorem zonalT_cos (n : ℤ) (θ : ℝ) :
    zonalT n (cos θ)=cos ((n:ℝ)*θ) := T_real_cos θ n

/-- Cosine difference, including coincident/end-point angular charts. -/
theorem zonalT_difference (n : ℕ) (θ φ : ℝ) :
    zonalT ((n:ℤ)+1) (cos (θ-φ))-zonalT ((n:ℤ)+1) (cos (θ+φ))=
      2*sin ((n+1:ℝ)*θ)*sin ((n+1:ℝ)*φ) := by
  rw [zonalT_cos,zonalT_cos]
  push_cast
  rw [mul_sub,mul_add,cos_sub,cos_add]
  ring

/-- This actual one-dimensional chord integral of the Chebyshev
polynomial is the 4-dimensional normalized spherical product formula.
No orthogonality or harmonic-space assumption is used. -/
theorem zonalU_chord_average (n : ℕ) (θ φ : ℝ) (hφ : φ∈Icc 0 π) :
    (∫ t in -sin θ..sin θ,
      zonalU n (cos θ*cos φ+t*sin φ)) =
      (2*sin θ)*zonalU n (cos θ)*zonalU n (cos φ)/(n+1:ℝ) := by
  by_cases h0 : φ=0
  · subst φ
    simp [zonalU,U_eval_one,intervalIntegral.integral_const,smul_eq_mul]
    field_simp; ring
  by_cases hπ : φ=π
  · subst φ
    simp only [sin_pi,cos_pi,mul_neg_one,mul_zero,add_zero,intervalIntegral.integral_const,smul_eq_mul]
    simp only [zonalU,U_eval_neg,U_eval_one]
    push_cast
    field_simp; ring
  have hs : 0<sin φ := sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne hφ.1 (Ne.symm h0)) (lt_of_le_of_ne hφ.2 hπ)
  let A := (n+1:ℝ)*sin φ
  have hA : 0<A := by unfold A; positivity
  let F := fun t : ℝ => zonalT ((n:ℤ)+1) (cos θ*cos φ+t*sin φ)
  have hd (t : ℝ) :
      HasDerivAt F (A*zonalU n (cos θ*cos φ+t*sin φ)) t := by
    have hinner : HasDerivAt (fun s : ℝ => cos θ*cos φ+s*sin φ) (sin φ) t := by
      simpa using ((hasDerivAt_id t).mul_const (sin φ)).const_add (cos θ*cos φ)
    have houter : HasDerivAt (fun r : ℝ => (T ℝ ((n:ℤ)+1)).eval r)
        ((n+1:ℝ)*zonalU n (cos θ*cos φ+t*sin φ)) (cos θ*cos φ+t*sin φ) := by
      have h := (T ℝ ((n:ℤ)+1)).hasDerivAt (cos θ*cos φ+t*sin φ)
      rw [T_derivative_eq_U,show (n:ℤ)+1-1=(n:ℤ) by ring,
        Polynomial.eval_mul,Polynomial.eval_intCast] at h
      simpa [zonalU] using h
    have h := houter.comp t hinner
    change HasDerivAt F (((n+1:ℝ)*zonalU n (cos θ*cos φ+t*sin φ))*sin φ) t at h
    rw [show ((n+1:ℝ)*zonalU n (cos θ*cos φ+t*sin φ))*sin φ=
      A*zonalU n (cos θ*cos φ+t*sin φ) by unfold A; ring] at h
    exact h
  have hInt : IntervalIntegrable
      (fun t => A*zonalU n (cos θ*cos φ+t*sin φ)) volume (-sin θ) (sin θ) :=
    (continuous_const.mul ((zonalU_continuous n).comp (by fun_prop))).intervalIntegrable _ _
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=-sin θ) (b:=sin θ) (fun t _ => hd t) hInt
  rw [intervalIntegral.integral_const_mul] at hF
  have he1 : cos θ*cos φ+sin θ*sin φ=cos (θ-φ) := (cos_sub θ φ).symm
  have he2 : cos θ*cos φ+(-sin θ)*sin φ=cos (θ+φ) := by rw [cos_add]; ring
  change A*(∫ t in -sin θ..sin θ, zonalU n (cos θ*cos φ+t*sin φ))=
    zonalT ((n:ℤ)+1) (cos θ*cos φ+sin θ*sin φ)-
      zonalT ((n:ℤ)+1) (cos θ*cos φ+(-sin θ)*sin φ) at hF
  rw [he1,he2,zonalT_difference,← zonalU_cos n θ,← zonalU_cos n φ] at hF
  apply (mul_left_cancel₀ hA.ne')
  rw [hF]
  unfold A
  field_simp

theorem integral_cos_integer (k : ℤ) :
    (∫ θ in 0..π, cos ((k:ℝ)*θ))=if k=0 then π else 0 := by
  by_cases hk : k=0
  · simp [hk]
  · rw [ite_eq_right hk]
    have h := integral_eval_T_real_measureT_of_ne_zero hk
    rw [integral_measureT_eq_integral_cos] at h
    simpa [T_real_cos] using h

/-- Exact U-orthogonality in the S³ one-coordinate law sin² θ dθ. -/
theorem zonalU_orthogonality (m n : ℕ) :
    (∫ θ in 0..π, zonalU m (cos θ)*zonalU n (cos θ)*(sin θ)^2) =
      if m=n then π/2 else 0 := by
  have hp (θ : ℝ) : zonalU m (cos θ)*zonalU n (cos θ)*(sin θ)^2 =
      (cos ((((m:ℤ)-(n:ℤ):ℤ):ℝ)*θ)-cos ((((m:ℤ)+(n:ℤ)+2:ℤ):ℝ)*θ))/2 := by
    rw [show zonalU m (cos θ)*zonalU n (cos θ)*(sin θ)^2 =
      (zonalU m (cos θ)*sin θ)*(zonalU n (cos θ)*sin θ) by ring,
      zonalU_cos,zonalU_cos]
    push_cast
    rw [show ((m:ℝ)-(n:ℝ))*θ=(m+1:ℝ)*θ-(n+1:ℝ)*θ by ring,
      show ((m:ℝ)+(n:ℝ)+2)*θ=(m+1:ℝ)*θ+(n+1:ℝ)*θ by ring,
      cos_sub,cos_add]
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (f:=fun θ : ℝ => cos ((((m:ℤ)-(n:ℤ):ℤ):ℝ)*θ))
      (g:=fun θ : ℝ => cos ((((m:ℤ)+(n:ℤ)+2:ℤ):ℝ)*θ))
      ((show Continuous (fun θ : ℝ=>cos ((((m:ℤ)-(n:ℤ):ℤ):ℝ)*θ)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun θ : ℝ=>cos ((((m:ℤ)+(n:ℤ)+2:ℤ):ℝ)*θ)) by fun_prop).intervalIntegrable _ _),
    integral_cos_integer,integral_cos_integer]
  have hsum : (m:ℤ)+(n:ℤ)+2≠0 := by omega
  rw [ite_eq_right hsum]
  by_cases h : m=n
  · subst n; simp
  · have hdiff : (m:ℤ)-(n:ℤ)≠0 := by omega
    simp [h,hdiff]

/-- Exact normalized disk marginal convolution, after the change
x=cos θ in the first disk coordinate, whose Jacobian is sin θ.
The factor 1/π is the disk probability measure normalization. -/
def zonalDiskConvolution (m n : ℕ) (φ : ℝ) : ℝ :=
  (1/π)*(∫ θ in 0..π, zonalU m (cos θ)*sin θ*
    (∫ t in -sin θ..sin θ,zonalU n (cos θ*cos φ+t*sin φ)))

theorem zonalDiskConvolution_exact (m n : ℕ) (φ : ℝ) (hφ : φ∈Icc 0 π) :
    zonalDiskConvolution m n φ =
      if m=n then zonalU n (cos φ)/(n+1:ℝ) else 0 := by
  unfold zonalDiskConvolution
  simp_rw [zonalU_chord_average n _ φ hφ]
  have he (θ : ℝ) :
      zonalU m (cos θ)*sin θ*
        (2*sin θ*zonalU n (cos θ)*zonalU n (cos φ)/(n+1:ℝ)) =
      (2*zonalU n (cos φ)/(n+1:ℝ))*
        (zonalU m (cos θ)*zonalU n (cos θ)*(sin θ)^2) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,zonalU_orthogonality]
  by_cases h : m=n
  · rw [ite_eq_left h,ite_eq_left h]
    field_simp [pi_ne_zero]
  · simp [h]

#print axioms zonalU_chord_average
#print axioms zonalU_orthogonality
#print axioms zonalDiskConvolution_exact

end Wigner.Opposing.Tube
