module
public import WignerSteinStreetShearControlDot
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Literal radial derivative of the actual symmetric Cayley product.
This closes the algebraic identification of the control data from
Supplement §5.1; the singular Radon L² estimate is not assumed here. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator

theorem den_deriv (x : ℝ) : HasDerivAt den (2*x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)
  convert h using 1
  · rfl
  · simp

theorem u_deriv (x : ℝ) : HasDerivAt u (-4*x/(den x)^2) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).div
    (den_deriv x) (den_pos x).ne'
  convert h using 1
  · rfl
  · simp [den]
    field_simp
    ring

theorem v_deriv (x : ℝ) : HasDerivAt v (2*(1-x^2)/(den x)^2) x := by
  have h := ((hasDerivAt_id x).const_mul (2:ℝ)).div (den_deriv x) (den_pos x).ne'
  convert h using 1
  · rfl
  · simp [den]
    field_simp
    ring

theorem sqrt_den_pos (x : ℝ) : 0 < Real.sqrt (den x) := Real.sqrt_pos.2 (den_pos x)
theorem sqrt_den_sq (x : ℝ) : Real.sqrt (den x)^2 = den x :=
  Real.sq_sqrt (den_pos x).le

theorem h0_deriv (y : ℝ) : HasDerivAt h0 (-y/(Real.sqrt (den y))^3) y := by
  have h := ((den_deriv y).sqrt (den_pos y).ne').inv (sqrt_den_pos y).ne'
  convert h using 1
  · rfl
  · field_simp [(sqrt_den_pos y).ne']

theorem h1_deriv (y : ℝ) : HasDerivAt h1 (1/(Real.sqrt (den y))^3) y := by
  have h := (hasDerivAt_id y).mul (h0_deriv y)
  convert h using 1
  · rfl
  · simp only [h0,id_eq]
    field_simp [(sqrt_den_pos y).ne']
    rw [sqrt_den_sq]
    unfold den
    ring

def cxPrime (e x : ℝ) : M :=
  (-4*x/(den x)^2) • (1:M) + (2*(1-x^2)/(den x)^2) • A e

def halfPrime (e y : ℝ) : M :=
  (-y/(Real.sqrt (den y))^3) • (1:M) +
    (1/(Real.sqrt (den y))^3) • B e

theorem cx_deriv (e x : ℝ) : HasDerivAt (cx e) (cxPrime e x) x := by
  exact ((u_deriv x).smul_const (1:M)).add ((v_deriv x).smul_const (A e))

theorem half_deriv (e y : ℝ) : HasDerivAt (half e) (halfPrime e y) y := by
  exact ((h0_deriv y).smul_const (1:M)).add ((h1_deriv y).smul_const (B e))

theorem cxPrime_right (e x : ℝ) :
    cxPrime e x * cx e (-x) = a0 x • A e := by
  simp only [cxPrime,cx,A_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a0,u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem halfPrime_right (e y : ℝ) :
    halfPrime e y * half e (-y) = b0 y • B e := by
  simp only [halfPrime,half,h0_neg,h1,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b0,h0,den_neg,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [(sqrt_den_pos y).ne',(den_pos y).ne'] <;>
    rw [show Real.sqrt (den y)^4 = den y ^ 2 from by rw [show (4:ℕ)=2*2 by decide,pow_mul,sqrt_den_sq]] <;>
    unfold den <;> ring

theorem cxRay_deriv (e x : ℝ) :
    HasDerivAt (fun t : ℝ => cx e (t*x)) (x • cxPrime e x) 1 := by
  have h : HasDerivAt (fun t : ℝ => t*x) x 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const x
  have hc : HasDerivAt (cx e) (cxPrime e x) ((fun t : ℝ => t*x) 1) := by
    simpa using cx_deriv e x
  exact hc.scomp (1:ℝ) h

theorem halfRay_deriv (e y : ℝ) :
    HasDerivAt (fun t : ℝ => half e (t*y)) (y • halfPrime e y) 1 := by
  have h : HasDerivAt (fun t : ℝ => t*y) y 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const y
  have hc : HasDerivAt (half e) (halfPrime e y) ((fun t : ℝ => t*y) 1) := by
    simpa using half_deriv e y
  exact hc.scomp (1:ℝ) h

def symmetric (e x y : ℝ) : M := half e y * cx e x * half e y

theorem symmetric_inv (e x y : ℝ) :
    symmetric e x y * symmetric e (-x) (-y) = (1:M) := by
  unfold symmetric
  have hH (V : M) : half e y * (half e (-y)*V) = V := by
    rw [←mul_assoc,half_inv,one_mul]
  have hC (V : M) : cx e x * (cx e (-x)*V) = V := by
    rw [←mul_assoc,cx_inv,one_mul]
  simp only [mul_assoc,hH,hC,half_inv]

theorem symmetric_inv' (e x y : ℝ) :
    symmetric e (-x) (-y) * symmetric e x y = (1:M) := by
  simpa only [neg_neg] using symmetric_inv e (-x) (-y)

theorem symmetricRay_hasDeriv (e x y : ℝ) :
    HasDerivAt (fun t : ℝ => symmetric e (t*x) (t*y))
      (((y • halfPrime e y)*cx e x+half e y*(x • cxPrime e x))*half e y +
        (half e y*cx e x)*(y • halfPrime e y)) 1 := by
  have h := ((halfRay_deriv e y).mul (cxRay_deriv e x)).mul (halfRay_deriv e y)
  simpa [symmetric,one_mul] using! h

theorem symmetricRay_deriv (e x y : ℝ) :
    deriv (fun t : ℝ => symmetric e (t*x) (t*y)) 1 =
      ((y • halfPrime e y)*cx e x+half e y*(x • cxPrime e x))*half e y +
        (half e y*cx e x)*(y • halfPrime e y) :=
  (symmetricRay_hasDeriv e x y).deriv

theorem cxPrime_eq_right (e x : ℝ) :
    x • cxPrime e x = ((x*a0 x) • A e)*cx e x := by
  calc
    _ = (x • cxPrime e x) * (cx e (-x)*cx e x) := by rw [cx_inv',mul_one]
    _ = (x • (cxPrime e x * cx e (-x)))*cx e x := by
      rw [←mul_assoc,smul_mul_assoc]
    _ = _ := by rw [cxPrime_right,smul_smul]

theorem halfPrime_eq_right (e y : ℝ) :
    y • halfPrime e y = ((y*b0 y) • B e)*half e y := by
  calc
    _ = (y • halfPrime e y) * (half e (-y)*half e y) := by rw [half_inv',mul_one]
    _ = (y • (halfPrime e y * half e (-y)))*half e y := by
      rw [←mul_assoc,smul_mul_assoc]
    _ = _ := by rw [halfPrime_right,smul_smul]

/-- This is the actual Euler Maurer--Cartan matrix of the product in
Lemma 5.1. The right-invariant chart uses D(symmetric) times its inverse;
the opposite chart convention reverses the product consistently. -/
theorem actual_radialLog (e x y : ℝ) :
    deriv (fun t : ℝ => symmetric e (t*x) (t*y)) 1 *
      symmetric e (-x) (-y) = radialLog e x y := by
  rw [symmetricRay_deriv,cxPrime_eq_right,halfPrime_eq_right]
  have hH (V : M) : half e y * (half e (-y)*V) = V := by
    rw [←mul_assoc,half_inv,one_mul]
  have hC (V : M) : cx e x * (cx e (-x)*V) = V := by
    rw [←mul_assoc,cx_inv,one_mul]
  simp only [symmetric,add_mul,mul_assoc,hH,hC,half_inv,
    smul_mul_assoc,mul_smul_comm]
  unfold radialLog
  rw [←adY_actual,←adY_actual,adX]
  simp only [mul_assoc,mul_one]

/-- For the actual right translation h ↦ h*S(t), Street's infinitesimal
field uses S(t)⁻¹ D S(t). The symmetric inverse identity changes the
opposite Maurer--Cartan convention into exactly this one. -/
theorem actual_left_radialLog (e x y : ℝ) :
    symmetric e (-x) (-y) *
      deriv (fun t : ℝ => symmetric e (t*x) (t*y)) 1 =
      -radialLog e (-x) (-y) := by
  let f : ℝ → M := fun t => symmetric e (t*x) (t*y)
  let g : ℝ → M := fun t => symmetric e (t*(-x)) (t*(-y))
  have hf : DifferentiableAt ℝ f 1 := (symmetricRay_hasDeriv e x y).differentiableAt
  have hg : DifferentiableAt ℝ g 1 := (symmetricRay_hasDeriv e (-x) (-y)).differentiableAt
  have he : (fun t => g t * f t) = fun _ => (1:M) := by
    funext t
    dsimp [f,g]
    simpa only [mul_neg] using symmetric_inv' e (t*x) (t*y)
  have hd := (hg.hasDerivAt.mul hf.hasDerivAt).deriv
  change deriv (fun t => g t * f t) 1 = deriv g 1 * f 1 + g 1 * deriv f 1 at hd
  erw [he,deriv_const] at hd
  have hw : deriv g 1 * symmetric e x y = radialLog e (-x) (-y) := by
    simpa [g] using actual_radialLog e (-x) (-y)
  simp only [f,g,one_mul] at hd
  change (0:M) = deriv g 1 * symmetric e x y + symmetric e (-x) (-y) * deriv f 1 at hd
  rw [hw] at hd
  change symmetric e (-x) (-y) * deriv f 1 = -radialLog e (-x) (-y)
  exact eq_neg_of_add_eq_zero_right hd.symm

theorem actual_augmented_control (e x y : ℝ) :
    (deriv (fun t : ℝ => symmetric e (t*x) (t*y)) 1 *
      symmetric e (-x) (-y),(x,y)) =
      x • X1 e + y • Y1 e + (x^3/den x) • X3 e +
      (y^3/den y) • Y3 e + (x*y*mixed11 e x y) • C11 e +
      (x*y^2*mixed12 e x y) • C12 e + (x^2*y*mixed21 x y) • C21 e := by
  rw [actual_radialLog,augmented_radial_control]

/-- The character coordinates in the right-translation convention.
The formal degrees of the seven terms remain (1,0),(0,1),(3,0),(0,3),
(1,1),(1,2),(2,1), independently of both character frequencies. -/
theorem right_translation_augmented_control (e x y : ℝ) :
    (symmetric e (-x) (-y) *
      deriv (fun t : ℝ => symmetric e (t*x) (t*y)) 1,(x,y)) =
      x • X1 e + y • Y1 e + (x^3/den x) • X3 e +
      (y^3/den y) • Y3 e - (x*y*mixed11 e (-x) (-y)) • C11 e +
      (x*y^2*mixed12 e (-x) (-y)) • C12 e +
      (x^2*y*mixed21 (-x) (-y)) • C21 e := by
  rw [actual_left_radialLog]
  have h := congrArg Neg.neg (augmented_radial_control e (-x) (-y))
  change (-(radialLog e (-x) (-y),(-x,-y)):Aug) = _ at h
  convert h using 1
  · simp
  · simp only [den_neg]
    module

#print axioms right_translation_augmented_control
#print axioms actual_left_radialLog
#print axioms symmetricRay_hasDeriv
#print axioms den_deriv
#print axioms u_deriv
#print axioms v_deriv
#print axioms h0_deriv
#print axioms h1_deriv
#print axioms cx_deriv
#print axioms half_deriv
#print axioms cxPrime_right
#print axioms halfPrime_right
#print axioms cxRay_deriv
#print axioms halfRay_deriv
#print axioms symmetric_inv
#print axioms symmetric_inv'
#print axioms symmetricRay_deriv
#print axioms cxPrime_eq_right
#print axioms halfPrime_eq_right
#print axioms actual_radialLog
#print axioms actual_augmented_control

end WignerPaperISteinStreet
end
