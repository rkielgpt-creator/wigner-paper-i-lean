module
public import WignerSupplementOneAxisWordDerivativeDot
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

/-! # Exact finite type of the limiting fourfold Jacobian

The determinant is homogeneous of degree five.  Its actual value at
(1/2,1,5/4,2) is -9/256.  Polynomial differentiation gives a constant
fifth directional derivative, rather than a numerical rank test. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix Polynomial
open scoped Matrix Polynomial

def lineDetTerms : List (ℤ × (Fin 4 → ℕ)) :=
  [(12,![2,1,2,0]),(12,![1,1,2,1]),(6,![0,3,2,0]),
   (-18,![0,2,2,1]),(-6,![0,1,4,0]),(12,![0,1,3,1]),
   (-12,![1,1,1,2]),(-6,![0,3,0,2]),(12,![0,2,1,2]),
   (-6,![2,2,1,0]),(12,![1,2,1,1]),(-6,![0,4,1,0]),
   (6,![0,2,3,0]),(-6,![0,1,2,2]),(6,![2,2,0,1]),
   (6,![0,4,0,1]),(6,![2,0,2,1]),(-18,![1,2,2,0]),
   (6,![1,0,4,0]),(-12,![1,0,3,1]),(6,![1,2,0,2]),
   (-12,![2,1,1,1]),(-6,![2,0,3,0]),(6,![1,0,2,2]),
   (-12,![1,3,0,1]),(12,![1,3,1,0])]

def lineDetMonomial {R : Type*} [CommRing R] (t : Fin 4 → R) (m : Fin 4 → ℕ) : R :=
  (t 0)^(m 0)*(t 1)^(m 1)*(t 2)^(m 2)*(t 3)^(m 3)

def lineDetSum {R : Type*} [CommRing R] (t : Fin 4 → R) :
    List (ℤ × (Fin 4 → ℕ)) → R :=
  List.foldr (fun q z => (q.1:R)*lineDetMonomial t q.2+z) 0

theorem lineDetSum_cons_dot {R : Type*} [CommRing R] (t : Fin 4 → R)
    (c : ℤ) (m : Fin 4 → ℕ) (s : List (ℤ × (Fin 4 → ℕ))) :
    lineDetSum t ((c,m)::s)=(c:R)*lineDetMonomial t m+lineDetSum t s := rfl

theorem lineDetTerms_homogeneous_dot :
    ∀ q ∈ lineDetTerms, q.2 0+q.2 1+q.2 2+q.2 3=5 := by
  intro q hq
  simp only [lineDetTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst q <;> decide

theorem lineLimitDet_eq_poly_dot (t : LineRawPoint) :
    (lineLimitJacobian t).det=lineDetSum t lineDetTerms := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    lineLimitJacobian,lineLimitZRow,Fin.succAbove,lineDetSum,lineDetTerms,lineDetMonomial] <;> ring

def lineAffinePoly (t u : LineRawPoint) (i : Fin 4) : ℝ[X] :=
  Polynomial.C (t i)+Polynomial.C (u i)*Polynomial.X

theorem lineAffinePoly_degree_dot (t u : LineRawPoint) (i : Fin 4) (h : u i≠0) :
    (lineAffinePoly t u i).natDegree=1 := by
  rw [lineAffinePoly,Polynomial.natDegree_C_add,
    Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr h),Polynomial.natDegree_X]

theorem lineAffinePoly_lc_dot (t u : LineRawPoint) (i : Fin 4) (h : u i≠0) :
    (lineAffinePoly t u i).leadingCoeff=u i := by
  rw [Polynomial.leadingCoeff,lineAffinePoly_degree_dot t u i h]
  simp [lineAffinePoly,Polynomial.coeff_add,Polynomial.coeff_C_mul]

/-- All four-direction components here are nonzero, so the
leading degree of each homogeneous monomial is its total degree. -/
theorem lineDetMonomial_poly_degree_lc_dot (t u : LineRawPoint) (m : Fin 4 → ℕ)
    (hu : ∀ i, u i≠0) :
    (lineDetMonomial (lineAffinePoly t u) m).natDegree=m 0+m 1+m 2+m 3 ∧
    (lineDetMonomial (lineAffinePoly t u) m).leadingCoeff=lineDetMonomial u m := by
  let p (i : Fin 4) := (lineAffinePoly t u i)^(m i)
  have hl (i : Fin 4) : (p i).leadingCoeff=(u i)^(m i) := by
    unfold p
    rw [Polynomial.leadingCoeff_pow,lineAffinePoly_lc_dot t u i (hu i)]
  have hn (i : Fin 4) : (p i).leadingCoeff≠0 := by rw [hl]; exact pow_ne_zero _ (hu i)
  have hd (i : Fin 4) : (p i).natDegree=m i := by
    unfold p
    rw [Polynomial.natDegree_pow' (pow_ne_zero _ (by
      rw [lineAffinePoly_lc_dot t u i (hu i)]; exact hu i)),
      lineAffinePoly_degree_dot t u i (hu i),mul_one]
  have h01 : ((p 0*p 1).leadingCoeff)≠0 := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_ne_zero (hn 0) (hn 1)
  have h012 : ((p 0*p 1*p 2).leadingCoeff)≠0 := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_ne_zero h01 (hn 2)
  constructor
  · change (p 0*p 1*p 2*p 3).natDegree=_
    rw [Polynomial.natDegree_mul' (mul_ne_zero h012 (hn 3)),
      Polynomial.natDegree_mul' (mul_ne_zero h01 (hn 2)),
      Polynomial.natDegree_mul' (mul_ne_zero (hn 0) (hn 1)),hd,hd,hd,hd]
  · change (p 0*p 1*p 2*p 3).leadingCoeff=_
    simp only [Polynomial.leadingCoeff_mul,hl,lineDetMonomial]

theorem linePoly_degree5_derivative_dot (P : ℝ[X]) (h : P.natDegree=5) :
    Polynomial.derivative^[5] P=Polynomial.C (120*P.leadingCoeff) := by
  have hd : (Polynomial.derivative^[5] P).natDegree≤0 := by
    simpa only [h,Nat.sub_self] using Polynomial.natDegree_iterate_derivative P 5
  rw [Polynomial.eq_C_of_natDegree_le_zero hd]
  congr 1
  rw [Polynomial.coeff_iterate_derivative]
  norm_num [Polynomial.leadingCoeff,h,nsmul_eq_mul]

theorem linePoly_derivative_add_dot (n : ℕ) (P Q : ℝ[X]) :
    Polynomial.derivative^[n] (P+Q)=
      Polynomial.derivative^[n] P+Polynomial.derivative^[n] Q := by
  induction n generalizing P Q with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,Polynomial.derivative_add]

theorem lineDetSum_derivative5_dot (terms : List (ℤ × (Fin 4 → ℕ)))
    (hdeg : ∀ q ∈ terms, q.2 0+q.2 1+q.2 2+q.2 3=5)
    (t u : LineRawPoint) (hu : ∀ i, u i≠0) :
    Polynomial.derivative^[5] (lineDetSum (lineAffinePoly t u) terms)=
      Polynomial.C (120*lineDetSum u terms) := by
  induction terms with
  | nil => simp [lineDetSum]
  | cons q qs ih =>
    obtain ⟨hd,hl⟩ := lineDetMonomial_poly_degree_lc_dot t u q.2 hu
    have hd' : (lineDetMonomial (lineAffinePoly t u) q.2).natDegree=5 :=
      hd.trans (hdeg q (List.mem_cons_self))
    have ht := linePoly_degree5_derivative_dot _ hd'
    rw [hl] at ht
    have hs := ih (fun q hq => hdeg q (List.mem_cons_of_mem _ hq))
    rcases q with ⟨z,m⟩
    simp only [lineDetSum_cons_dot,linePoly_derivative_add_dot,
      Polynomial.iterate_derivative_intCast_mul,ht,hs,map_add,map_mul,map_intCast,map_ofNat]
    ring

theorem lineDetSum_affine_eval_dot (terms : List (ℤ × (Fin 4 → ℕ)))
    (t u : LineRawPoint) (h : ℝ) :
    (lineDetSum (lineAffinePoly t u) terms).eval h=lineDetSum (t+h • u) terms := by
  induction terms with
  | nil => simp [lineDetSum]
  | cons q qs ih =>
    rcases q with ⟨z,m⟩
    simp only [lineDetSum_cons_dot,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_intCast,ih,lineDetMonomial,Polynomial.eval_pow,
      lineAffinePoly,Polynomial.eval_C,Polynomial.eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem linePolynomial_iteratedDeriv_eval_dot (P : ℝ[X]) (n : ℕ) (h : ℝ) :
    iteratedDeriv n (fun x => P.eval x) h=(Polynomial.derivative^[n] P).eval h := by
  induction n generalizing P with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ',Function.iterate_succ_apply]
    have he : deriv (fun x => P.eval x)=fun x => P.derivative.eval x :=
      funext (fun x => (P.hasDerivAt x).deriv)
    rw [he,ih]

/-- Uniform fifth derivative in one fixed direction, on the entire
limiting parameter chart. -/
theorem lineLimitDet_fifth_dot (t : LineRawPoint) (h : ℝ) :
    iteratedDeriv 5 (fun s => (lineLimitJacobian (t+s • lineFiniteTypeDirection)).det) h=
      -(135/32:ℝ) := by
  have hu (i : Fin 4) : lineFiniteTypeDirection i≠0 := by
    fin_cases i <;> norm_num [lineFiniteTypeDirection]
  let P := lineDetSum (lineAffinePoly t lineFiniteTypeDirection) lineDetTerms
  have hp : (fun s : ℝ => (lineLimitJacobian (t+s • lineFiniteTypeDirection)).det)=
      fun s => P.eval s := by
    funext s
    rw [lineLimitDet_eq_poly_dot]
    exact (lineDetSum_affine_eval_dot lineDetTerms t lineFiniteTypeDirection s).symm
  rw [hp,linePolynomial_iteratedDeriv_eval_dot]
  change (Polynomial.derivative^[5] (lineDetSum (lineAffinePoly t lineFiniteTypeDirection)
    lineDetTerms)).eval h=_
  rw [lineDetSum_derivative5_dot lineDetTerms lineDetTerms_homogeneous_dot
    t lineFiniteTypeDirection hu,Polynomial.eval_C,←lineLimitDet_eq_poly_dot,
    lineLimitJacobian_nonzero_dot]
  norm_num

#print axioms lineDetTerms_homogeneous_dot
#print axioms lineLimitDet_eq_poly_dot
#print axioms lineAffinePoly_degree_dot
#print axioms lineAffinePoly_lc_dot
#print axioms lineDetMonomial_poly_degree_lc_dot
#print axioms linePoly_degree5_derivative_dot
#print axioms linePoly_derivative_add_dot
#print axioms lineDetSum_derivative5_dot
#print axioms lineDetSum_affine_eval_dot
#print axioms linePolynomial_iteratedDeriv_eval_dot
#print axioms lineLimitDet_fifth_dot
end Wigner.SupplementLine
end
