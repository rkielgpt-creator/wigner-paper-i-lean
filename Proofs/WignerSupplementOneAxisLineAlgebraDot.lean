module
public import WignerSteinStreetShearControlDot
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

/-! # Actual one-axis opposing-shear raw Cayley algebra

The fixed physical conversion is x = 2π·x_phys, y = 2π·y_phys.
We work in the existing author's one-mode generators (det P=det Q=1).
The relative curve is conjugated by I+xA; this conjugation is constant
in y. Its scalar and trace-free coefficients are exact rational
expressions in the bounded compactification coordinates σ,k.
No analytic Radon estimate is used. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

def lineC (e : ℝ) : ℝ := -WignerPaperISteinStreet.c e

def lineSigma (x : ℝ) : ℝ := (1+x^2)⁻¹

def lineK (x : ℝ) : ℝ := lineSigma x*x

def lineMixedDen (e x y : ℝ) : ℝ := 1+x^2+2*lineC e*x*y+y^2

def lineRawDen (e σ k y : ℝ) : ℝ := 1+2*lineC e*k*y+σ*y^2

theorem lineC_eq_dot (e : ℝ) : lineC e=1+e^2/2 := by
  unfold lineC WignerPaperISteinStreet.c
  ring

theorem lineSigma_pos_dot (x : ℝ) : 0<lineSigma x := by
  unfold lineSigma
  positivity

theorem lineSigma_le_dot (x : ℝ) : lineSigma x≤1 := by
  unfold lineSigma
  rw [← one_div]
  exact (div_le_one (by positivity : 0<1+x^2)).mpr (by linarith [sq_nonneg x])

theorem lineSigma_k_sq_dot (x : ℝ) :
    lineK x^2+lineSigma x^2=lineSigma x := by
  unfold lineK lineSigma
  field_simp [show (1+x^2:ℝ)≠0 by positivity] <;> ring

theorem lineK_abs_dot (x : ℝ) : |lineK x|≤1/2 := by
  unfold lineK lineSigma
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(1+x^2:ℝ)⁻¹),inv_mul_eq_div,
    div_le_iff₀ (by positivity : 0<1+x^2)]
  nlinarith only [sq_nonneg (|x|-1),sq_abs x]

theorem lineRawDen_exact_dot (e x y : ℝ) :
    lineRawDen e (lineSigma x) (lineK x) y=lineMixedDen e x y/(1+x^2) := by
  unfold lineRawDen lineK lineSigma lineMixedDen
  field_simp [show (1+x^2:ℝ)≠0 by positivity] <;> ring

/-- Uniform positive denominator on the normalized strip. -/
theorem lineRawDen_lower_dot (e : ℝ) {σ k y : ℝ}
    (hσ : 0≤σ) (hk : |k|≤1/2) (hy : |y|≤1/(2*(1+|lineC e|))) :
    (1/2:ℝ)≤lineRawDen e σ k y := by
  have hpos : 0<1+|lineC e| := by positivity
  have hy' := (le_div_iff₀ (by positivity : 0<2*(1+|lineC e|))).mp hy
  have hmul : 2*|lineC e| * |k| * |y|≤1/2 := by
    calc
      _≤2*|lineC e| * (1/2)*|y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (abs_nonneg _)
      _=|lineC e| * |y| := by ring
      _≤1/2 := by nlinarith only [hy',abs_nonneg y]
  have hneg : -(1/2:ℝ)≤2*lineC e*k*y := by
    have h := neg_abs_le (2*lineC e*k*y)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith
  unfold lineRawDen
  nlinarith only [hneg,mul_nonneg hσ (sq_nonneg y)]

def lineMixedGenerator (e x y : ℝ) : M := x • A e+y • B e

def lineMixedCayley (e x y : ℝ) : M :=
  ((2-lineMixedDen e x y)/lineMixedDen e x y) • (1:M)+
    (2/lineMixedDen e x y) • lineMixedGenerator e x y

theorem lineMixed_det_dot (e x y : ℝ) :
    ((1:M)-lineMixedGenerator e x y).det=lineMixedDen e x y := by
  rw [Matrix.det_fin_two]
  simp [lineMixedGenerator,A_entries,B_entries,lineMixedDen,lineC_eq_dot,b]
  ring

theorem lineMixedCayley_left_dot (e x y : ℝ)
    (h : lineMixedDen e x y≠0) :
    ((1:M)-lineMixedGenerator e x y)*lineMixedCayley e x y =
      (1:M)+lineMixedGenerator e x y := by
  unfold lineMixedCayley lineMixedGenerator
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;>
    field_simp [h] <;> simp only [lineMixedDen,lineC_eq_dot] <;> ring

theorem lineMixedCayley_literal_dot (e x y : ℝ)
    (h : lineMixedDen e x y≠0) :
    lineMixedCayley e x y =
      ((1:M)-lineMixedGenerator e x y)⁻¹*((1:M)+lineMixedGenerator e x y) := by
  have hu : IsUnit (((1:M)-lineMixedGenerator e x y).det) := by
    rw [lineMixed_det_dot]
    exact isUnit_iff_ne_zero.mpr h
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hu).mul_left_cancel
  rw [lineMixedCayley_left_dot e x y h,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]

def lineS (e x : ℝ) : M := (1:M)+x • A e

def lineSinv (e x : ℝ) : M := lineSigma x • ((1:M)-x • A e)

theorem lineS_det_dot (e x : ℝ) : (lineS e x).det=1+x^2 := by
  rw [Matrix.det_fin_two]
  simp [lineS,A_entries,b]
  ring

theorem lineS_inv_dot (e x : ℝ) : lineS e x*lineSinv e x=(1:M) := by
  unfold lineS lineSinv lineSigma
  rw [A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;>
    field_simp [show (1+x^2:ℝ)≠0 by positivity] <;> ring

theorem lineSinv_S_dot (e x : ℝ) : lineSinv e x*lineS e x=(1:M) := by
  unfold lineS lineSinv lineSigma
  rw [A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;>
    field_simp [show (1+x^2:ℝ)≠0 by positivity] <;> ring

def lineRelative (e x y : ℝ) : M := cx e (-x)*lineMixedCayley e x y

def lineRawScalar (e σ k y : ℝ) : ℝ := 1-2*σ^2*y^2/lineRawDen e σ k y

def lineRawTracefree (e σ k y : ℝ) : M :=
  (2*σ*y/lineRawDen e σ k y) • (B e+(k*y) • A e)

def lineRawMatrix (e σ k y : ℝ) : M :=
  lineRawScalar e σ k y • (1:M)+lineRawTracefree e σ k y

/-- Exact raw chart, including the conjugation, in the author's
literal relative Cayley orientation C(xA)⁻¹ C(xA+yB). -/
theorem lineRelative_raw_exact_dot (e x y : ℝ)
    (h : lineMixedDen e x y≠0) :
    lineS e x*lineRelative e x y*lineSinv e x =
      lineRawMatrix e (lineSigma x) (lineK x) y := by
  have hs : lineS e x*cx e (-x)=(1:M)-x • A e := by
    simpa only [lineS,neg_smul,neg_neg,sub_eq_add_neg] using cx_cayley_left e (-x)
  rw [lineRelative,←Matrix.mul_assoc,hs]
  unfold lineRawMatrix lineRawScalar lineRawTracefree lineSinv lineMixedCayley lineMixedGenerator
  rw [lineRawDen_exact_dot]
  simp only [lineK,lineSigma]
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,b] <;>
    field_simp [h,show (1+x^2:ℝ)≠0 by positivity] <;>
    simp only [lineMixedDen,lineC_eq_dot] <;> ring

/-- Direct trace-free identity at the degenerate axis x=0. -/
theorem lineRawMatrix_zero_axis_dot (e y : ℝ) :
    lineRawMatrix e 1 0 y=cy e y := by
  unfold lineRawMatrix lineRawScalar lineRawTracefree lineRawDen cy u v den
  simp only [one_pow,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_smul]
  congr 1
  field_simp [show (1+y^2:ℝ)≠0 by positivity] <;> ring

/-- At the compactified end σ=k=0 the relative curve is exactly I. -/
theorem lineRawMatrix_infty_dot (e y : ℝ) :
    lineRawMatrix e 0 0 y=(1:M) := by
  simp [lineRawMatrix,lineRawScalar,lineRawTracefree,lineRawDen]

#print axioms lineC_eq_dot
#print axioms lineSigma_pos_dot
#print axioms lineSigma_le_dot
#print axioms lineSigma_k_sq_dot
#print axioms lineK_abs_dot
#print axioms lineRawDen_exact_dot
#print axioms lineRawDen_lower_dot
#print axioms lineMixed_det_dot
#print axioms lineMixedCayley_left_dot
#print axioms lineMixedCayley_literal_dot
#print axioms lineS_det_dot
#print axioms lineS_inv_dot
#print axioms lineSinv_S_dot
#print axioms lineRelative_raw_exact_dot
#print axioms lineRawMatrix_zero_axis_dot
#print axioms lineRawMatrix_infty_dot
end Wigner.SupplementLine
end
