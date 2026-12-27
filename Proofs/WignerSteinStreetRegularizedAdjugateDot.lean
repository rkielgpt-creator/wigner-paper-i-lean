module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section
/-! Singular-safe determinant regularization for the actual
Stein--Street scalar (5.1) pushforward smoothing argument. No
nonsingularity assumption is needed at the bad determinant set.
This supplies the algebra and one-dimensional derivative estimates
used by the parameter integration by parts, not an AO bound alone. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix BigOperators ContDiff

def safeRecipDot (ε x:ℝ) : ℝ:=x/(x^2+ε^2)
def safeThetaDot (ε x:ℝ) : ℝ:=x^2/(x^2+ε^2)

theorem safeDen_pos_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    0<x^2+ε^2 := by positivity

theorem safeTheta_bounds_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    0≤safeThetaDot ε x ∧ safeThetaDot ε x≤1 := by
  unfold safeThetaDot
  have h:=safeDen_pos_dot hε x
  exact ⟨div_nonneg (sq_nonneg _) h.le,
    (div_le_iff₀ h).2 (by nlinarith [sq_nonneg ε])⟩

theorem safeRecip_mul_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    x*safeRecipDot ε x=safeThetaDot ε x := by
  unfold safeRecipDot safeThetaDot
  field_simp [(safeDen_pos_dot hε x).ne']

theorem safeTheta_one_sub_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    1-safeThetaDot ε x=ε^2/(x^2+ε^2) := by
  unfold safeThetaDot
  field_simp [(safeDen_pos_dot hε x).ne']; ring

theorem safeRecip_abs_le_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    |safeRecipDot ε x|≤1/ε := by
  unfold safeRecipDot
  rw [abs_div,abs_of_pos (safeDen_pos_dot hε x)]
  apply (div_le_div_iff₀ (safeDen_pos_dot hε x) hε).2
  nlinarith [sq_nonneg (|x|-ε),sq_abs x]

theorem safeRecip_hasDerivAt_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    HasDerivAt (safeRecipDot ε) ((ε^2-x^2)/(x^2+ε^2)^2) x := by
  have hden : HasDerivAt (fun y:ℝ=>y^2+ε^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).add_const (ε^2) using 1
    · funext y; simp [Pi.pow_apply, id_eq, add_comm]
    · simp [id_eq, mul_comm]
  have h:= (hasDerivAt_id x).div hden (safeDen_pos_dot hε x).ne'
  convert h using 1
  · rfl
  · simp only [id_eq]; ring

theorem safeRecip_deriv_abs_le_dot {ε:ℝ} (hε:0<ε) (x:ℝ) :
    |deriv (safeRecipDot ε) x|≤1/ε^2 := by
  rw [(safeRecip_hasDerivAt_dot hε x).deriv,abs_div,
    abs_of_pos (pow_pos (safeDen_pos_dot hε x) 2)]
  apply (div_le_div_iff₀ (pow_pos (safeDen_pos_dot hε x) 2)
    (by positivity : 0<ε^2)).2
  have habs:|ε^2-x^2|≤x^2+ε^2:=abs_le.mpr
    ⟨by nlinarith [sq_nonneg ε],by nlinarith [sq_nonneg x]⟩
  calc
    _ ≤ (x^2+ε^2)*ε^2:=mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    _ ≤ (x^2+ε^2)*(x^2+ε^2):=mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg x]) (safeDen_pos_dot hε x).le
    _ = _ := by ring

theorem safeRecip_contDiff_dot {ε:ℝ} (hε:0<ε) (n:ℕ∞ω) :
    ContDiff ℝ n (safeRecipDot ε) := by
  unfold safeRecipDot
  exact contDiff_id.div ((contDiff_id.pow 2).add contDiff_const)
    (fun x=>(safeDen_pos_dot hε x).ne')

theorem safeTheta_contDiff_dot {ε:ℝ} (hε:0<ε) (n:ℕ∞ω) :
    ContDiff ℝ n (safeThetaDot ε) := by
  unfold safeThetaDot
  exact (contDiff_id.pow 2).div ((contDiff_id.pow 2).add contDiff_const)
    (fun x=>(safeDen_pos_dot hε x).ne')

/-- Outside the determinant sublevel sqrt ε the discarded weight
is at most ε. This is the exact loss used below. -/
theorem safeTheta_residual_small_dot {ε:ℝ} (hε:0<ε) {x:ℝ}
    (hx:Real.sqrt ε≤|x|) :
    1-safeThetaDot ε x≤ε := by
  rw [safeTheta_one_sub_dot hε]
  apply (div_le_iff₀ (safeDen_pos_dot hε x)).2
  have h:=pow_le_pow_left₀ (Real.sqrt_nonneg ε) hx 2
  rw [Real.sq_sqrt hε.le,sq_abs] at h
  calc
    ε^2 = ε*ε := by ring
    _ ≤ ε*x^2 := mul_le_mul_of_nonneg_left h hε.le
    _ ≤ ε*(x^2+ε^2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ε]) hε.le

/-- A determinant-free regularized adjugate inverse. -/
def safeAdjugateVecDot {ι:Type*} [Fintype ι] [DecidableEq ι]
    (ε:ℝ) (W:Matrix ι ι ℝ) (v:ι→ℝ) : ι→ℝ :=
  safeRecipDot ε W.det • (W.adjugate*ᵥv)

theorem safeAdjugate_identity_dot {ι:Type*} [Fintype ι] [DecidableEq ι]
    {ε:ℝ} (hε:0<ε) (W:Matrix ι ι ℝ) (v:ι→ℝ) :
    W*ᵥsafeAdjugateVecDot ε W v=safeThetaDot ε W.det • v := by
  unfold safeAdjugateVecDot
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_comm (safeRecipDot ε W.det),
    safeRecip_mul_dot hε]

/-- Exact derivative of the scalar regularizing product along ANY
one-dimensional parameter path. Both factors' actual derivatives
are inputs; the regularizing inverse introduces only ε^-1/ε^-2. -/
theorem safeRecip_product_derivative_dot {ε:ℝ} (hε:0<ε)
    {D A:ℝ→ℝ} {t:ℝ} {D' A':ℝ}
    (hD:HasDerivAt D D' t) (hA:HasDerivAt A A' t) :
    HasDerivAt (fun s=>safeRecipDot ε (D s)*A s)
      (((ε^2-(D t)^2)/((D t)^2+ε^2)^2)*D'*A t+
        safeRecipDot ε (D t)*A') t := by
  exact ((safeRecip_hasDerivAt_dot hε (D t)).comp t hD).mul hA

theorem safeRecip_product_derivative_bound_dot {ε:ℝ} (hε:0<ε)
    {D A:ℝ→ℝ} {t:ℝ} {D' A':ℝ}
    (hD:HasDerivAt D D' t) (hA:HasDerivAt A A' t) :
    |deriv (fun s=>safeRecipDot ε (D s)*A s) t|≤
        (1/ε^2) * |D'| * |A t| + (1/ε) * |A'| := by
  rw [(safeRecip_product_derivative_dot hε hD hA).deriv]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  apply add_le_add
  · have hrecip:=safeRecip_deriv_abs_le_dot hε (D t)
    rw [(safeRecip_hasDerivAt_dot hε (D t)).deriv] at hrecip
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrecip (abs_nonneg _)) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (safeRecip_abs_le_dot hε _) (abs_nonneg _)

#print axioms safeRecip_mul_dot
#print axioms safeTheta_one_sub_dot
#print axioms safeRecip_deriv_abs_le_dot
#print axioms safeTheta_residual_small_dot
#print axioms safeAdjugate_identity_dot
#print axioms safeRecip_product_derivative_bound_dot
end WignerPaperISteinStreet
