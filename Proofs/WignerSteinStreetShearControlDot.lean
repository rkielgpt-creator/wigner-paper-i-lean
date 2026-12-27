module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! Paper I supplement §5.1, **actual opposing-shear blocks**.
The Cayley generators repeat this two-dimensional block in every mode.
We use the radial Maurer--Cartan derivative, not an assumed matrix
Baker--Campbell--Hausdorff theorem.  The analytic scalar estimate itself
is separate; the lemmas here establish its exact graded control data. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def b (e : ℝ) : ℝ := 1 + e^2/4
def P (e : ℝ) : M := !![1,e/2; e/2,b e]
def Q (e : ℝ) : M := !![1,-e/2; -e/2,b e]
def J : M := !![0,1; -1,0]
def A (e : ℝ) : M := J * P e
def B (e : ℝ) : M := J * Q e
def c (e : ℝ) : ℝ := -1 - e^2/2
def bracket (X Y : M) : M := X*Y - Y*X
def Z (e : ℝ) : M := bracket (A e) (B e)
def D (e : ℝ) : M := A e + c e • B e
def E (e : ℝ) : M := B e + c e • A e

theorem A_entries (e : ℝ) :
    A e = !![e/2,b e; -1,-e/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,J,P,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem B_entries (e : ℝ) :
    B e = !![-e/2,b e; -1,e/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,J,Q,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem P_det (e : ℝ) : (P e).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [P,b]
  ring

theorem Q_det (e : ℝ) : (Q e).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [Q,b]
  ring

theorem A_sq (e : ℝ) : A e * A e = -(1:M) := by
  rw [A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem B_sq (e : ℝ) : B e * B e = -(1:M) := by
  rw [B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem anti (e : ℝ) : A e * B e + B e * A e = (2*c e) • (1:M) := by
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,c,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem BZ (e : ℝ) : bracket (B e) (Z e) = (4:ℝ) • D e := by
  simp only [Z,D,bracket]
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,c,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem AZ (e : ℝ) : bracket (A e) (Z e) = (-4:ℝ) • E e := by
  simp only [Z,E,bracket]
  rw [A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,c,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def den (x : ℝ) : ℝ := 1+x^2
theorem den_pos (x : ℝ) : 0 < den x := by unfold den; positivity
theorem den_neg (x : ℝ) : den (-x) = den x := by unfold den; ring
def u (x : ℝ) : ℝ := (1-x^2)/den x
def v (x : ℝ) : ℝ := 2*x/den x
def a0 (x : ℝ) : ℝ := 2/den x
def b0 (y : ℝ) : ℝ := 1/den y

theorem u_sq_add_v_sq (x : ℝ) : u x^2 + v x^2 = 1 := by
  unfold u v den
  field_simp
  ring

def cx (e x : ℝ) : M := u x • (1:M) + v x • A e
def cy (e y : ℝ) : M := u y • (1:M) + v y • B e

/-- Exact Cayley defining relation. It fixes the sign convention in (5.1). -/
theorem cx_cayley_left (e x : ℝ) : ((1:M)-x•A e)*cx e x = (1:M)+x•A e := by
  simp only [cx,A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem cy_cayley_left (e y : ℝ) : ((1:M)-y•B e)*cy e y = (1:M)+y•B e := by
  simp only [cy,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem cx_inv (e x : ℝ) : cx e x * cx e (-x) = (1:M) := by
  simp only [cx,A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem cx_inv' (e x : ℝ) : cx e (-x) * cx e x = (1:M) := by
  simpa only [neg_neg] using cx_inv e (-x)

def halfNumerator (e y : ℝ) : M := (1:M)+y•B e
def h0 (y : ℝ) : ℝ := (Real.sqrt (den y))⁻¹
def h1 (y : ℝ) : ℝ := y*h0 y
def half (e y : ℝ) : M := h0 y • (1:M)+h1 y • B e

theorem half_eq (e y : ℝ) : half e y = h0 y • halfNumerator e y := by
  unfold half halfNumerator h1
  rw [smul_add,smul_smul,mul_comm (h0 y)]

theorem h0_sq (y : ℝ) : h0 y^2 = (den y)⁻¹ := by
  unfold h0
  rw [inv_pow,Real.sq_sqrt (den_pos y).le]

theorem h0_neg (y : ℝ) : h0 (-y) = h0 y := by simp [h0,den_neg]

theorem half_num_neg (e y : ℝ) :
    halfNumerator e y * halfNumerator e (-y) = den y • (1:M) := by
  simp only [halfNumerator,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [den,b,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem half_num_square (e y : ℝ) :
    halfNumerator e y * halfNumerator e y =
      (1-y^2) • (1:M)+(2*y) • B e := by
  simp only [halfNumerator,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem half_inv (e y : ℝ) : half e y * half e (-y) = (1:M) := by
  rw [half_eq,half_eq,h0_neg,smul_mul_smul,half_num_neg,←sq, h0_sq,smul_smul,
    inv_mul_cancel₀ (den_pos y).ne',one_smul]

theorem half_inv' (e y : ℝ) : half e (-y) * half e y = (1:M) := by
  simpa only [neg_neg] using half_inv e (-y)

/-- Continuous choice of the square root beginning at I. -/
theorem half_square (e y : ℝ) : half e y * half e y = cy e y := by
  rw [half_eq,smul_mul_smul,←sq,h0_sq,half_num_square,smul_add,
    smul_smul,smul_smul]
  unfold cy u v
  congr 1 <;> rw [div_eq_mul_inv,mul_comm]

def adY (e y : ℝ) (F : M) : M :=
  (den y)⁻¹ • (halfNumerator e y * F * halfNumerator e (-y))

def adX (e x : ℝ) (F : M) : M := cx e x * F * cx e (-x)

theorem adY_actual (e y : ℝ) (F : M) :
    half e y * F * half e (-y) = adY e y F := by
  rw [half_eq,half_eq,h0_neg,smul_mul_assoc,smul_mul_smul,←sq,h0_sq]
  rfl

theorem adY_A (e y : ℝ) :
    adY e y (A e) = A e - (y/den y) • Z e - (2*y^2/den y) • D e := by
  simp only [adY,halfNumerator,Z,bracket,D,A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [den,b,c,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem adY_Z (e y : ℝ) :
    adY e y (Z e) = u y • Z e + (4*y/den y) • D e := by
  simp only [adY,halfNumerator,Z,bracket,D,A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,den,b,c,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem adX_B (e x : ℝ) :
    adX e x (B e) = B e + (u x*v x) • Z e - (2*v x^2) • E e := by
  simp only [adX,cx,Z,bracket,E,A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,c,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem adY_B (e y : ℝ) : adY e y (B e) = B e := by
  simp only [adY,halfNumerator,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem adY_E (e y : ℝ) :
    adY e y (E e) = E e - (c e*y/den y) • Z e -
      (2*c e*y^2/den y) • D e := by
  simp only [adY,halfNumerator,E,Z,bracket,D,A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [den,b,c,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem adY_add (e y : ℝ) (F G : M) :
    adY e y (F+G) = adY e y F + adY e y G := by
  simp [adY,mul_add,add_mul,smul_add]

theorem adY_sub (e y : ℝ) (F G : M) :
    adY e y (F-G) = adY e y F - adY e y G := by
  simp [adY,mul_sub,sub_mul,smul_sub]

theorem adY_smul (e y k : ℝ) (F : M) :
    adY e y (k • F) = k • adY e y F := by
  simp [adY,smul_smul,mul_comm]

def radialLog (e x y : ℝ) : M :=
  (y*b0 y) • B e + (x*a0 x) • adY e y (A e) +
    (y*b0 y) • adY e y (adX e x (B e))

def mixed11 (e x y : ℝ) : ℝ :=
  -a0 x*b0 y + b0 y*u x*a0 x*u y + 2*c e*x*y*(b0 y)^2*(a0 x)^2
def mixed12 (e x y : ℝ) : ℝ :=
  -2*a0 x*b0 y + 4*(b0 y)^2*u x*a0 x +
    4*c e*x*y*(b0 y)^2*(a0 x)^2
def mixed21 (x y : ℝ) : ℝ := -2*b0 y*(a0 x)^2

/-- Entire rational control, no division by x/y and all scales allowed.
The formal degrees of Z,D,E are (1,1),(1,2),(2,1), respectively. -/
theorem radialLog_graded (e x y : ℝ) :
    radialLog e x y = (x*a0 x) • A e + (2*y*b0 y) • B e +
      (x*y*mixed11 e x y) • Z e + (x*y^2*mixed12 e x y) • D e +
      (x^2*y*mixed21 x y) • E e := by
  simp only [radialLog,adX_B,adY_add,adY_sub,adY_smul,adY_A,adY_B,adY_Z,adY_E]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  unfold mixed11 mixed12 mixed21 u v a0 b0
  field_simp [(den_pos x).ne',(den_pos y).ne']
  ring

theorem pure_factorization (x : ℝ) :
    x*a0 x = 2*x - 2*x^3/den x := by
  unfold a0 den
  field_simp
  ring

theorem pure_third (x : ℝ) :
    x*a0 x = 2*x - 2*x^3 + 2*x^5/den x := by
  unfold a0 den
  field_simp
  ring

abbrev Aug := M × (ℝ × ℝ)
def augBracket (X Y : Aug) : Aug := (bracket X.1 Y.1,(0,0))
def X1 (e : ℝ) : Aug := ((2:ℝ) • A e,(1,0))
def Y1 (e : ℝ) : Aug := ((2:ℝ) • B e,(0,1))
def X3 (e : ℝ) : Aug := ((-2:ℝ) • A e,(0,0))
def Y3 (e : ℝ) : Aug := ((-2:ℝ) • B e,(0,0))
def C11 (e : ℝ) : Aug := (1/4:ℝ) • augBracket (X1 e) (Y1 e)
def C12 (e : ℝ) : Aug := (1/8:ℝ) • augBracket (Y1 e) (C11 e)
def C21 (e : ℝ) : Aug := (-1/8:ℝ) • augBracket (X1 e) (C11 e)

theorem C11_eq (e : ℝ) : C11 e = (Z e,(0,0)) := by
  apply Prod.ext
  · change (1/4:ℝ) • bracket ((2:ℝ) • A e) ((2:ℝ) • B e) = Z e
    simp only [Z,bracket,smul_mul_smul,smul_sub,smul_smul]
    norm_num
  · simp [C11,augBracket]

theorem C12_eq (e : ℝ) : C12 e = (D e,(0,0)) := by
  unfold C12
  rw [C11_eq]
  apply Prod.ext
  · change (1/8:ℝ) • bracket ((2:ℝ) • B e) (Z e) = D e
    have h : bracket ((2:ℝ) • B e) (Z e) =
        (2:ℝ) • bracket (B e) (Z e) := by
      simp [bracket,smul_sub]
    rw [h,BZ,smul_smul,smul_smul]
    norm_num
  · simp [augBracket]

theorem C21_eq (e : ℝ) : C21 e = (E e,(0,0)) := by
  unfold C21
  rw [C11_eq]
  apply Prod.ext
  · change (-1/8:ℝ) • bracket ((2:ℝ) • A e) (Z e) = E e
    have h : bracket ((2:ℝ) • A e) (Z e) =
        (2:ℝ) • bracket (A e) (Z e) := by
      simp [bracket,smul_sub]
    rw [h,AZ,smul_smul,smul_smul]
    norm_num
  · simp [augBracket]

/-- The character coordinates are included, not treated as high-frequency
amplitude derivatives. Pure third coefficients have zero character
component and the brackets are those of pure first coefficients. -/
theorem augmented_radial_control (e x y : ℝ) :
    (radialLog e x y,(x,y)) =
      x • X1 e + y • Y1 e + (x^3/den x) • X3 e +
      (y^3/den y) • Y3 e + (x*y*mixed11 e x y) • C11 e +
      (x*y^2*mixed12 e x y) • C12 e + (x^2*y*mixed21 x y) • C21 e := by
  rw [radialLog_graded,C11_eq,C12_eq,C21_eq]
  apply Prod.ext
  · simp only [X1,Y1,X3,Y3,Prod.fst_add,Prod.smul_fst,smul_smul]
    rw [pure_factorization]
    have h : 2*y*b0 y = 2*y - 2*y^3/den y := by
      unfold b0 den
      field_simp
      ring
    rw [h]
    module
  · simp [X1,Y1,X3,Y3]

#print axioms A_entries
#print axioms B_entries
#print axioms P_det
#print axioms Q_det
#print axioms A_sq
#print axioms B_sq
#print axioms anti
#print axioms BZ
#print axioms AZ
#print axioms cx_cayley_left
#print axioms cy_cayley_left
#print axioms cx_inv
#print axioms half_inv
#print axioms half_square
#print axioms adY_actual
#print axioms adY_A
#print axioms adY_Z
#print axioms adX_B
#print axioms adY_B
#print axioms adY_E
#print axioms radialLog_graded
#print axioms pure_factorization
#print axioms pure_third
#print axioms C11_eq
#print axioms C12_eq
#print axioms C21_eq
#print axioms augmented_radial_control

end WignerPaperISteinStreet
end
