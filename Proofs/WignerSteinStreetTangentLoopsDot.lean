module
public import WignerSteinStreetAdaptedFrameDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-! Finite-type tangent witnesses for the actual product maps used in
the L² almost-orthogonality proof. Pure axis factors are restrictions
of the symmetric product to one parameter. The commutator loops are
actual matrix products, with the added character translations
cancelled identically. No endpoint determinant estimate is assumed. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator Topology

def groupMul (F G : Aug) : Aug := (F.1 * G.1,F.2+G.2)
def groupOne : Aug := ((1:M),(0,0))
def pureX (e δ s : ℝ) : Aug := (cx e (δ*s),(δ*s,0))
def pureY (e η s : ℝ) : Aug := (cy e (η*s),(0,η*s))

theorem cx_zero (e : ℝ) : cx e 0 = (1:M) := by simp [cx,u,v,den]
theorem cy_zero (e : ℝ) : cy e 0 = (1:M) := by simp [cy,u,v,den]

theorem cy_inv (e y : ℝ) : cy e y * cy e (-y) = (1:M) := by
  simp only [cy,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem cy_inv' (e y : ℝ) : cy e (-y) * cy e y = (1:M) := by
  simpa only [neg_neg] using cy_inv e (-y)

theorem pureX_inv (e δ s : ℝ) : groupMul (pureX e δ s) (pureX e δ (-s)) = groupOne := by
  simp [groupMul,pureX,groupOne,mul_neg,cx_inv]

theorem pureY_inv (e η s : ℝ) : groupMul (pureY e η s) (pureY e η (-s)) = groupOne := by
  simp [groupMul,pureY,groupOne,mul_neg,cy_inv]

def cyPrime (e y : ℝ) : M :=
  (-4*y/(den y)^2) • (1:M) + (2*(1-y^2)/(den y)^2) • B e

theorem cy_deriv (e y : ℝ) : HasDerivAt (cy e) (cyPrime e y) y := by
  exact ((u_deriv y).smul_const (1:M)).add ((v_deriv y).smul_const (B e))

theorem cyPrime_right (e y : ℝ) :
    cyPrime e y * cy e (-y) = a0 y • B e := by
  simp only [cyPrime,cy,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a0,u,v,den,b,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem cxPrime_zero (e : ℝ) : cxPrime e 0 = (2:ℝ) • A e := by simp [cxPrime,den]
theorem cyPrime_zero (e : ℝ) : cyPrime e 0 = (2:ℝ) • B e := by simp [cyPrime,den]

theorem cx_affine_deriv (e δ u : ℝ) :
    HasDerivAt (fun s : ℝ => cx e (δ*(u+s))) (δ • cxPrime e (δ*u)) 0 := by
  have h : HasDerivAt (fun s : ℝ => δ*(u+s)) δ 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) u).add (hasDerivAt_id 0)).const_mul δ
  have hc : HasDerivAt (cx e) (cxPrime e (δ*u)) ((fun s : ℝ => δ*(u+s)) 0) := by
    simpa using cx_deriv e (δ*u)
  exact hc.scomp (0:ℝ) h

theorem cy_affine_deriv (e η u : ℝ) :
    HasDerivAt (fun s : ℝ => cy e (η*(u+s))) (η • cyPrime e (η*u)) 0 := by
  have h : HasDerivAt (fun s : ℝ => η*(u+s)) η 0 := by
    simpa using ((hasDerivAt_const (0:ℝ) u).add (hasDerivAt_id 0)).const_mul η
  have hc : HasDerivAt (cy e) (cyPrime e (η*u)) ((fun s : ℝ => η*(u+s)) 0) := by
    simpa using cy_deriv e (η*u)
  exact hc.scomp (0:ℝ) h

/-- Third pure generator loop: moving the parameter and undoing the
two pure pieces fixes the group identity at s=0 for every u. -/
def thirdXLoop (e δ s u : ℝ) : Aug :=
  groupMul (groupMul (pureX e δ (u+s)) (pureX e δ (-u))) (pureX e δ (-s))
def thirdYLoop (e η s u : ℝ) : Aug :=
  groupMul (groupMul (pureY e η (u+s)) (pureY e η (-u))) (pureY e η (-s))

theorem thirdX_zero (e δ u : ℝ) : thirdXLoop e δ 0 u = groupOne := by
  simp [thirdXLoop,groupMul,pureX,groupOne,mul_neg,cx_inv,cx_zero]
theorem thirdY_zero (e η u : ℝ) : thirdYLoop e η 0 u = groupOne := by
  simp [thirdYLoop,groupMul,pureY,groupOne,mul_neg,cy_inv,cy_zero]

theorem thirdX_char_zero (e δ s u : ℝ) : (thirdXLoop e δ s u).2 = (0,0) := by
  simp only [thirdXLoop,groupMul,pureX,mul_neg]
  apply Prod.ext <;> simp
  ring
theorem thirdY_char_zero (e η s u : ℝ) : (thirdYLoop e η s u).2 = (0,0) := by
  simp only [thirdYLoop,groupMul,pureY,mul_neg]
  apply Prod.ext <;> simp
  ring

def tangent (F : ℝ → Aug) : Aug := (deriv (fun s => (F s).1) 0,
  (deriv (fun s => (F s).2.1) 0,deriv (fun s => (F s).2.2) 0))

/-! The derivative is taken in the matrix operator norm already used by
the source. Ordinary multiplication is a continuous bilinear map for
that exact norm. Building the map directly avoids the independent
NormedRing-to-topology instance inserted by the generic ring derivative
lemma. There is no change to the matrix function, norm or derivative. -/
def matrixMulCLMDot : M →L[ℝ] M →L[ℝ] M :=
  (LinearMap.mul ℝ M).mkContinuous₂ 1 (fun X Y => by
    simpa only [LinearMap.mul_apply',one_mul] using Matrix.linfty_opNorm_mul X Y)

theorem matrixMulCLM_apply_dot (X Y : M) : matrixMulCLMDot X Y = X*Y := rfl

/- Under the actual matrix product topology, a derivative is exactly
a derivative of each of its four real entries. This follows from the
TVS little-o definition, not from any independently derived norm
topology. -/
set_option backward.isDefEq.respectTransparency false in
theorem pi2_isLittleOTVS_iff_dot (F : ℝ→Fin 2→Fin 2→ℝ) (g : ℝ→ℝ) (t : ℝ) :
    F =o[ℝ;𝓝 t] g ↔ ∀ i j,(fun s=>F s i j) =o[ℝ;𝓝 t] g := by
  rw [Asymptotics.isLittleOTVS_pi]
  simp_rw [Asymptotics.isLittleOTVS_pi]

set_option backward.isDefEq.respectTransparency false in
theorem matrixHasDerivAt_iff_entries_dot {f : ℝ→M} {f' : M} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j,HasDerivAt (fun s=>f s i j) (f' i j) t := by
  simp only [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact pi2_isLittleOTVS_iff_dot
    (fun s i j=>f s i j-f t i j-(s-t)•f' i j) (fun s=>s-t) t

set_option backward.isDefEq.respectTransparency false in
theorem matrixHasDerivAt_mul_dot {f g : ℝ → M} {f' g' : M} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  apply matrixHasDerivAt_iff_entries_dot.mpr
  intro i j
  have hF:=matrixHasDerivAt_iff_entries_dot.mp hf
  have hG:=matrixHasDerivAt_iff_entries_dot.mp hg
  have h0 : HasDerivAt (fun s=>f s i 0*g s 0 j)
      (f' i 0*g t 0 j+f t i 0*g' 0 j) t := (hF i 0).mul (hG 0 j)
  have h1 : HasDerivAt (fun s=>f s i 1*g s 1 j)
      (f' i 1*g t 1 j+f t i 1*g' 1 j) t := (hF i 1).mul (hG 1 j)
  have H := (h0.hasFDerivAt.add h1.hasFDerivAt).hasDerivAt
  convert H using 1
  · funext s
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  · simp [Matrix.mul_apply,Fin.sum_univ_two,ContinuousLinearMap.toSpanSingleton_apply]
    ring

theorem matrixHasDerivAt_mul_const_dot {f : ℝ → M} {f' : M} {t : ℝ}
    (hf : HasDerivAt f f' t) (X : M) :
    HasDerivAt (fun s => f s * X) (f' * X) t := by
  simpa only [mul_zero,add_zero] using
    matrixHasDerivAt_mul_dot hf (hasDerivAt_const t X)

theorem matrixHasDerivAt_const_mul_dot {f : ℝ → M} {f' : M} {t : ℝ}
    (hf : HasDerivAt f f' t) (X : M) :
    HasDerivAt (fun s => X * f s) (X * f') t := by
  simpa only [zero_mul,zero_add] using
    matrixHasDerivAt_mul_dot (hasDerivAt_const t X) hf

theorem thirdX_tangent_matrix (e δ u : ℝ) :
    deriv (fun s : ℝ => (thirdXLoop e δ s u).1) 0 =
      (δ*a0 (δ*u)-2*δ) • A e := by
  have h1 := cx_affine_deriv e δ u
  have h2 : HasDerivAt (fun s : ℝ => cx e (δ*(-s))) ((-δ) • cxPrime e 0) 0 := by
    simpa only [zero_add,neg_mul,mul_neg,mul_zero] using cx_affine_deriv e (-δ) 0
  have H := matrixHasDerivAt_mul_dot (matrixHasDerivAt_mul_const_dot h1 (cx e (-(δ*u)))) h2
  have hD : HasDerivAt (fun s : ℝ => (thirdXLoop e δ s u).1)
      ((δ*a0 (δ*u)-2*δ) • A e) 0 := by
    convert H using 1
    · funext s
      simp [thirdXLoop,groupMul,pureX,mul_neg]
    · simp [cx_zero,cx_inv,cxPrime_right,cxPrime_zero,smul_smul]
      module
  exact hD.deriv

theorem thirdY_tangent_matrix (e η u : ℝ) :
    deriv (fun s : ℝ => (thirdYLoop e η s u).1) 0 =
      (η*a0 (η*u)-2*η) • B e := by
  have h1 := cy_affine_deriv e η u
  have h2 : HasDerivAt (fun s : ℝ => cy e (η*(-s))) ((-η) • cyPrime e 0) 0 := by
    simpa only [zero_add,neg_mul,mul_neg,mul_zero] using cy_affine_deriv e (-η) 0
  have H := matrixHasDerivAt_mul_dot (matrixHasDerivAt_mul_const_dot h1 (cy e (-(η*u)))) h2
  have hD : HasDerivAt (fun s : ℝ => (thirdYLoop e η s u).1)
      ((η*a0 (η*u)-2*η) • B e) 0 := by
    convert H using 1
    · funext s
      simp [thirdYLoop,groupMul,pureY,mul_neg]
    · simp [cy_zero,cy_inv,cyPrime_right,cyPrime_zero,smul_smul]
      module
  exact hD.deriv

theorem thirdX_tangent (e δ η u : ℝ) :
    tangent (fun s => thirdXLoop e δ s u) =
      (u^2/den (δ*u)) • scaledGen e δ η 2 := by
  unfold tangent
  rw [thirdX_tangent_matrix]
  simp only [thirdX_char_zero,deriv_const,scaledGen,gen,degree,X3]
  apply Prod.ext
  · change (δ*a0 (δ*u)-2*δ) • A e = (u^2/den (δ*u)) • ((δ^3*η^0) • ((-2:ℝ) • A e))
    simp only [pow_zero,mul_one,smul_smul]
    congr 1
    unfold a0 den
    field_simp
    ring
  · simp

theorem thirdY_tangent (e δ η u : ℝ) :
    tangent (fun s => thirdYLoop e η s u) =
      (u^2/den (η*u)) • scaledGen e δ η 3 := by
  unfold tangent
  rw [thirdY_tangent_matrix]
  simp only [thirdY_char_zero,deriv_const,scaledGen,gen,degree,Y3]
  apply Prod.ext
  · change (η*a0 (η*u)-2*η) • B e = (u^2/den (η*u)) • ((δ^0*η^3) • ((-2:ℝ) • B e))
    simp only [pow_zero,one_mul,smul_smul]
    congr 1
    unfold a0 den
    field_simp
    ring
  · simp

def loopYX (e δ η s u : ℝ) : Aug :=
  groupMul (groupMul (groupMul (pureY e η u) (pureX e δ s))
    (pureY e η (-u))) (pureX e δ (-s))
def loopXY (e δ η s u : ℝ) : Aug :=
  groupMul (groupMul (groupMul (pureX e δ u) (pureY e η s))
    (pureX e δ (-u))) (pureY e η (-s))

theorem loopYX_zero (e δ η u : ℝ) : loopYX e δ η 0 u = groupOne := by
  simp [loopYX,groupMul,pureX,pureY,groupOne,mul_neg,cx_zero,cy_inv]
theorem loopXY_zero (e δ η u : ℝ) : loopXY e δ η 0 u = groupOne := by
  simp [loopXY,groupMul,pureX,pureY,groupOne,mul_neg,cy_zero,cx_inv]

theorem loopYX_char_zero (e δ η s u : ℝ) : (loopYX e δ η s u).2 = (0,0) := by
  simp only [loopYX,groupMul,pureX,pureY,mul_neg]
  apply Prod.ext <;> simp
theorem loopXY_char_zero (e δ η s u : ℝ) : (loopXY e δ η s u).2 = (0,0) := by
  simp only [loopXY,groupMul,pureX,pureY,mul_neg]
  apply Prod.ext <;> simp

def adCy (e y : ℝ) (F : M) : M := cy e y * F * cy e (-y)

theorem adCy_A (e y : ℝ) :
    adCy e y (A e) = A e - (u y*v y) • Z e - (2*v y^2) • D e := by
  simp only [adCy,cy,Z,bracket,D,A_entries,B_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [u,v,den,b,c,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem loopYX_tangent_matrix (e δ η u : ℝ) :
    deriv (fun s : ℝ => (loopYX e δ η s u).1) 0 =
      (2*δ) • (adCy e (η*u) (A e)-A e) := by
  have h1 : HasDerivAt (fun s : ℝ => cx e (δ*s)) (δ • cxPrime e 0) 0 := by
    simpa only [zero_add,mul_zero] using cx_affine_deriv e δ 0
  have h2 : HasDerivAt (fun s : ℝ => cx e (δ*(-s))) ((-δ) • cxPrime e 0) 0 := by
    simpa only [zero_add,neg_mul,mul_neg,mul_zero] using cx_affine_deriv e (-δ) 0
  have H := matrixHasDerivAt_mul_dot
    (matrixHasDerivAt_mul_const_dot (matrixHasDerivAt_const_mul_dot h1 (cy e (η*u)))
      (cy e (-(η*u)))) h2
  have hD : HasDerivAt (fun s : ℝ => (loopYX e δ η s u).1)
      ((2*δ) • (adCy e (η*u) (A e)-A e)) 0 := by
    convert H using 1
    · funext s
      simp [loopYX,groupMul,pureX,pureY,mul_neg]
    · simp [cx_zero,cy_inv,cxPrime_zero,adCy,smul_sub,smul_smul]
      module
  exact hD.deriv

theorem loopXY_tangent_matrix (e δ η u : ℝ) :
    deriv (fun s : ℝ => (loopXY e δ η s u).1) 0 =
      (2*η) • (adX e (δ*u) (B e)-B e) := by
  have h1 : HasDerivAt (fun s : ℝ => cy e (η*s)) (η • cyPrime e 0) 0 := by
    simpa only [zero_add,mul_zero] using cy_affine_deriv e η 0
  have h2 : HasDerivAt (fun s : ℝ => cy e (η*(-s))) ((-η) • cyPrime e 0) 0 := by
    simpa only [zero_add,neg_mul,mul_neg,mul_zero] using cy_affine_deriv e (-η) 0
  have H := matrixHasDerivAt_mul_dot
    (matrixHasDerivAt_mul_const_dot (matrixHasDerivAt_const_mul_dot h1 (cx e (δ*u)))
      (cx e (-(δ*u)))) h2
  have hD : HasDerivAt (fun s : ℝ => (loopXY e δ η s u).1)
      ((2*η) • (adX e (δ*u) (B e)-B e)) 0 := by
    convert H using 1
    · funext s
      simp [loopXY,groupMul,pureX,pureY,mul_neg]
    · simp [cy_zero,cx_inv,cyPrime_zero,adX,smul_sub,smul_smul]
      module
  exact hD.deriv

/-- All tangent coefficients below are at the actual loop s=0. The
first and second u derivatives pick out Z and D/E at their exact
scaled degrees and with numerical coefficients independent of scales. -/
theorem loopYX_tangent (e δ η t : ℝ) :
    tangent (fun s => loopYX e δ η s t) =
      (-2*t*u (η*t)*a0 (η*t)) • scaledGen e δ η 4 -
      (4*t^2*(a0 (η*t))^2) • scaledGen e δ η 5 := by
  unfold tangent
  rw [loopYX_tangent_matrix,adCy_A]
  simp only [loopYX_char_zero,deriv_const,scaledGen,gen,degree,C11_eq,C12_eq]
  apply Prod.ext
  · change (2*δ) • (A e-(u (η*t)*v (η*t)) • Z e-(2*v (η*t)^2) • D e-A e) =
      (-2*t*u (η*t)*a0 (η*t)) • ((δ^1*η^1) • Z e) -
      (4*t^2*(a0 (η*t))^2) • ((δ^1*η^2) • D e)
    simp only [pow_one,smul_sub,smul_smul]
    unfold v a0
    module
  · simp

theorem loopXY_tangent (e δ η t : ℝ) :
    tangent (fun s => loopXY e δ η s t) =
      (2*t*u (δ*t)*a0 (δ*t)) • scaledGen e δ η 4 -
      (4*t^2*(a0 (δ*t))^2) • scaledGen e δ η 6 := by
  unfold tangent
  rw [loopXY_tangent_matrix,adX_B]
  simp only [loopXY_char_zero,deriv_const,scaledGen,gen,degree,C11_eq,C21_eq]
  apply Prod.ext
  · change (2*η) • (B e+(u (δ*t)*v (δ*t)) • Z e-(2*v (δ*t)^2) • E e-B e) =
      (2*t*u (δ*t)*a0 (δ*t)) • ((δ^1*η^1) • Z e) -
      (4*t^2*(a0 (δ*t))^2) • ((δ^2*η^1) • E e)
    simp only [pow_one,smul_sub,smul_add,smul_smul]
    unfold v a0
    module
  · simp

#print axioms matrixMulCLM_apply_dot
#print axioms pi2_isLittleOTVS_iff_dot
#print axioms matrixHasDerivAt_iff_entries_dot
#print axioms matrixHasDerivAt_mul_dot
#print axioms matrixHasDerivAt_mul_const_dot
#print axioms matrixHasDerivAt_const_mul_dot
#print axioms cy_inv
#print axioms cy_deriv
#print axioms cyPrime_right
#print axioms thirdX_zero
#print axioms thirdY_zero
#print axioms thirdX_char_zero
#print axioms thirdY_char_zero
#print axioms thirdX_tangent
#print axioms thirdY_tangent
#print axioms loopYX_zero
#print axioms loopXY_zero
#print axioms loopYX_char_zero
#print axioms loopXY_char_zero
#print axioms adCy_A
#print axioms loopYX_tangent
#print axioms loopXY_tangent

end WignerPaperISteinStreet
end
