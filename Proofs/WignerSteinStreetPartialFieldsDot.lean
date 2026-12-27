module
public import WignerSteinStreetFullProductDot

@[expose] public section

/-! Separate fine-axis derivatives of the actual symmetric Cayley map.
The radial control by itself does not give the cancellation estimate
for an arbitrary product dyadic mask. These partial derivatives retain
the small/coarse ratio in the axis in which cancellation is used. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators

def partialXLog (e x y : ℝ) : M := a0 x • adY e y (A e)
def partialYLog (e x y : ℝ) : M :=
  b0 y • B e + b0 y • adY e y (adX e x (B e))

theorem cxPrime_as_right (e x : ℝ) :
    cxPrime e x = (a0 x • A e) * cx e x := by
  calc
    _ = cxPrime e x * (cx e (-x)*cx e x) := by rw [cx_inv',mul_one]
    _ = _ := by rw [←mul_assoc,cxPrime_right]

theorem halfPrime_as_right (e y : ℝ) :
    halfPrime e y = (b0 y • B e) * half e y := by
  calc
    _ = halfPrime e y * (half e (-y)*half e y) := by rw [half_inv',mul_one]
    _ = _ := by rw [←mul_assoc,halfPrime_right]

theorem symmetricX_hasDeriv (e x y : ℝ) :
    HasDerivAt (fun t => symmetric e t y)
      (half e y * cxPrime e x * half e y) x := by
  exact matrixHasDerivAt_mul_const_dot (matrixHasDerivAt_const_mul_dot (cx_deriv e x) (half e y)) (half e y)

theorem symmetricY_hasDeriv (e x y : ℝ) :
    HasDerivAt (fun t => symmetric e x t)
      (halfPrime e y * cx e x * half e y +
        half e y * cx e x * halfPrime e y) y := by
  exact matrixHasDerivAt_mul_dot (matrixHasDerivAt_mul_const_dot (half_deriv e y) (cx e x)) (half_deriv e y)

theorem actual_partialXLog (e x y : ℝ) :
    deriv (fun t => symmetric e t y) x * symmetric e (-x) (-y) =
      partialXLog e x y := by
  rw [(symmetricX_hasDeriv e x y).deriv,cxPrime_as_right]
  have hH (V : M) : half e y * (half e (-y)*V) = V := by
    rw [←mul_assoc,half_inv,one_mul]
  have hC (V : M) : cx e x * (cx e (-x)*V) = V := by
    rw [←mul_assoc,cx_inv,one_mul]
  simp only [symmetric,mul_assoc,hH,hC,mul_smul_comm,smul_mul_assoc]
  unfold partialXLog
  rw [←adY_actual]
  simp only [mul_assoc]

theorem actual_partialYLog (e x y : ℝ) :
    deriv (fun t => symmetric e x t) y * symmetric e (-x) (-y) =
      partialYLog e x y := by
  rw [(symmetricY_hasDeriv e x y).deriv,halfPrime_as_right]
  have hH (V : M) : half e y * (half e (-y)*V) = V := by
    rw [←mul_assoc,half_inv,one_mul]
  have hC (V : M) : cx e x * (cx e (-x)*V) = V := by
    rw [←mul_assoc,cx_inv,one_mul]
  simp only [symmetric,add_mul,mul_assoc,hH,hC,half_inv,mul_smul_comm,smul_mul_assoc]
  unfold partialYLog
  rw [←adY_actual,adX]
  simp only [mul_assoc,mul_one]

theorem actual_left_partialXLog (e x y : ℝ) :
    symmetric e (-x) (-y) * deriv (fun t => symmetric e t y) x =
      partialXLog e (-x) (-y) := by
  let F : ℝ → M := fun t => symmetric e t y
  let G : ℝ → M := fun t => symmetric e (-t) (-y)
  have hF : HasDerivAt F (half e y*cxPrime e x*half e y) x := symmetricX_hasDeriv e x y
  have hG0 := symmetricX_hasDeriv e (-x) (-y)
  have hG : HasDerivAt G ((-1:ℝ) • (half e (-y)*cxPrime e (-x)*half e (-y))) x :=
    hG0.scomp x ((hasDerivAt_id x).neg)
  have hprod := matrixHasDerivAt_mul_dot hG hF
  have he : (fun t => G t * F t) = fun _ => (1:M) := by
    funext t
    exact symmetric_inv' e t y
  rw [he] at hprod
  have hzero := hprod.unique (hasDerivAt_const x (1:M))
  have hact := actual_partialXLog e (-x) (-y)
  rw [hG0.deriv] at hact
  simp only [neg_neg] at hact
  change G x * deriv F x = _
  rw [hF.deriv]
  simp only [F,G,neg_one_smul,neg_mul] at hzero
  rw [hact] at hzero
  exact (neg_add_eq_zero.mp hzero).symm

theorem actual_left_partialYLog (e x y : ℝ) :
    symmetric e (-x) (-y) * deriv (fun t => symmetric e x t) y =
      partialYLog e (-x) (-y) := by
  let F : ℝ → M := fun t => symmetric e x t
  let G : ℝ → M := fun t => symmetric e (-x) (-t)
  have hF : HasDerivAt F (halfPrime e y*cx e x*half e y+half e y*cx e x*halfPrime e y) y :=
    symmetricY_hasDeriv e x y
  have hG0 := symmetricY_hasDeriv e (-x) (-y)
  have hG : HasDerivAt G ((-1:ℝ) • (halfPrime e (-y)*cx e (-x)*half e (-y)+
    half e (-y)*cx e (-x)*halfPrime e (-y))) y := hG0.scomp y ((hasDerivAt_id y).neg)
  have hprod := matrixHasDerivAt_mul_dot hG hF
  have he : (fun t => G t * F t) = fun _ => (1:M) := by
    funext t
    exact symmetric_inv' e x t
  rw [he] at hprod
  have hzero := hprod.unique (hasDerivAt_const y (1:M))
  have hact := actual_partialYLog e (-x) (-y)
  rw [hG0.deriv] at hact
  simp only [neg_neg] at hact
  change G y * deriv F y = _
  rw [hF.deriv]
  simp only [F,G,neg_one_smul,neg_mul] at hzero
  rw [hact] at hzero
  exact (neg_add_eq_zero.mp hzero).symm

def p11 (x y : ℝ) : ℝ := -a0 x*b0 y
def p12 (x y : ℝ) : ℝ := -2*a0 x*b0 y
def q11 (e x y : ℝ) : ℝ :=
  b0 y*u x*a0 x*u y + 2*c e*x*y*(b0 y)^2*(a0 x)^2
def q12 (e x y : ℝ) : ℝ :=
  4*(b0 y)^2*u x*a0 x + 4*c e*x*y*(b0 y)^2*(a0 x)^2
def q21 (x y : ℝ) : ℝ := -2*b0 y*(a0 x)^2

theorem partialX_graded (e x y : ℝ) :
    (partialXLog e x y,(1,0)) =
      X1 e + (x^2/den x) • X3 e +
      (y*p11 x y) • C11 e + (y^2*p12 x y) • C12 e := by
  rw [C11_eq,C12_eq]
  apply Prod.ext
  · simp only [partialXLog,adY_A,smul_sub,smul_smul,X1,X3,Prod.fst_add,Prod.smul_fst]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    unfold p11 p12 a0 b0 den
    field_simp
    ring
  · simp [X1,X3]

theorem partialY_graded (e x y : ℝ) :
    (partialYLog e x y,(0,1)) =
      Y1 e + (y^2/den y) • Y3 e +
      (x*q11 e x y) • C11 e + (x*y*q12 e x y) • C12 e +
      (x^2*q21 x y) • C21 e := by
  rw [C11_eq,C12_eq,C21_eq]
  apply Prod.ext
  · simp only [partialYLog,adX_B,adY_add,adY_sub,adY_smul,adY_B,
      adY_Z,adY_E,smul_add,smul_sub,smul_smul,Y1,Y3,Prod.fst_add,Prod.smul_fst]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    unfold q11 q12 q21 u v a0 b0 den
    field_simp
    ring
  · simp [Y1,Y3]

theorem scaledPartialX (e δ η X Y : ℝ) :
    δ • (partialXLog e (δ*X) (η*Y),(1,0)) =
      scaledGen e δ η 0 + (X^2/den (δ*X)) • scaledGen e δ η 2 +
      (Y*p11 (δ*X) (η*Y)) • scaledGen e δ η 4 +
      (Y^2*p12 (δ*X) (η*Y)) • scaledGen e δ η 5 := by
  rw [partialX_graded]
  norm_num [scaledGen,gen,degree,smul_add,smul_smul]
  module

theorem scaledPartialY (e δ η X Y : ℝ) :
    η • (partialYLog e (δ*X) (η*Y),(0,1)) =
      scaledGen e δ η 1 + (Y^2/den (η*Y)) • scaledGen e δ η 3 +
      (X*q11 e (δ*X) (η*Y)) • scaledGen e δ η 4 +
      (X*Y*q12 e (δ*X) (η*Y)) • scaledGen e δ η 5 +
      (X^2*q21 (δ*X) (η*Y)) • scaledGen e δ η 6 := by
  rw [partialY_graded]
  norm_num [scaledGen,gen,degree,smul_add,smul_smul]
  module

def partialCoeffX (δ η X Y : ℝ) (i : GI) : ℝ :=
  ![1,0,X^2/den (δ*X),0,Y*p11 (δ*X) (η*Y),Y^2*p12 (δ*X) (η*Y),0] i
def partialCoeffY (e δ η X Y : ℝ) (i : GI) : ℝ :=
  ![0,1,0,Y^2/den (η*Y),X*q11 e (δ*X) (η*Y),
      X*Y*q12 e (δ*X) (η*Y),X^2*q21 (δ*X) (η*Y)] i

theorem scaledPartialX_sum (e δ η X Y : ℝ) :
    δ • (partialXLog e (δ*X) (η*Y),(1,0)) =
      ∑ i : GI, partialCoeffX δ η X Y i • scaledGen e δ η i := by
  rw [scaledPartialX]
  simp [partialCoeffX,Fin.sum_univ_succ,add_assoc]

theorem scaledPartialY_sum (e δ η X Y : ℝ) :
    η • (partialYLog e (δ*X) (η*Y),(0,1)) =
      ∑ i : GI, partialCoeffY e δ η X Y i • scaledGen e δ η i := by
  rw [scaledPartialY]
  simp [partialCoeffY,Fin.sum_univ_succ,add_assoc]

/-- Exact fine-axis derivative factorization, with no ratio hypothesis
except nonzero coarse scales. The actual x-variable can be at the
small scale independently of the y-variable. -/
theorem finePartialX_general (e δ η d X Y : ℝ) (hd : δ ≠ 0)
    (pick : Fin 5 → GI) :
    frameCoords e δ η pick
      (d • (partialXLog e (δ*X) (η*Y),(1,0))) =
      (d/δ) • ∑ k : GI, partialCoeffX δ η X Y k •
        frameCoords e δ η pick (scaledGen e δ η k) := by
  have hs : frameCoords e δ η pick (∑ k : GI, partialCoeffX δ η X Y k • scaledGen e δ η k) =
      ∑ k : GI,partialCoeffX δ η X Y k • frameCoords e δ η pick (scaledGen e δ η k) := by
    simp only [map_sum,map_smul]
  rw [←hs,←scaledPartialX_sum,←map_smul,smul_smul]
  rw [show d/δ*δ=d by field_simp]

theorem finePartialY_general (e δ η d X Y : ℝ) (hd : η ≠ 0)
    (pick : Fin 5 → GI) :
    frameCoords e δ η pick
      (d • (partialYLog e (δ*X) (η*Y),(0,1))) =
      (d/η) • ∑ k : GI, partialCoeffY e δ η X Y k •
        frameCoords e δ η pick (scaledGen e δ η k) := by
  have hs : frameCoords e δ η pick (∑ k : GI, partialCoeffY e δ η X Y k • scaledGen e δ η k) =
      ∑ k : GI,partialCoeffY e δ η X Y k • frameCoords e δ η pick (scaledGen e δ η k) := by
    simp only [map_sum,map_smul]
  rw [←hs,←scaledPartialY_sum,←map_smul,smul_smul]
  rw [show d/η*η=d by field_simp]

theorem finePartialX_bound (e δ η d X Y C : ℝ) (hd : δ ≠ 0)
    (pick : Fin 5 → GI) (hm : IsMaxFrame e δ η pick)
    (hn : (frameMatrix e δ η pick).det ≠ 0)
    (hc : ∀ k : GI, |partialCoeffX δ η X Y k| ≤ C) (i : Fin 5) :
    |frameCoords e δ η pick
      (d • (partialXLog e (δ*X) (η*Y),(1,0))) i| ≤ |d/δ| * (7*C) := by
  rw [finePartialX_general e δ η d X Y hd pick,Pi.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : GI, C := by
      apply Finset.sum_le_sum
      intro k _
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (scaledGen_frameCoord_abs e δ η pick hm hn k i) (abs_nonneg _)).trans
        (by simpa using hc k)
    _ = _ := by simp

theorem finePartialY_bound (e δ η d X Y C : ℝ) (hd : η ≠ 0)
    (pick : Fin 5 → GI) (hm : IsMaxFrame e δ η pick)
    (hn : (frameMatrix e δ η pick).det ≠ 0)
    (hc : ∀ k : GI, |partialCoeffY e δ η X Y k| ≤ C) (i : Fin 5) :
    |frameCoords e δ η pick
      (d • (partialYLog e (δ*X) (η*Y),(0,1))) i| ≤ |d/η| * (7*C) := by
  rw [finePartialY_general e δ η d X Y hd pick,Pi.smul_apply,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : GI, C := by
      apply Finset.sum_le_sum
      intro k _
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (scaledGen_frameCoord_abs e δ η pick hm hn k i) (abs_nonneg _)).trans
        (by simpa using hc k)
    _ = _ := by simp

theorem den_ge_one (x : ℝ) : 1 ≤ den x := by unfold den; nlinarith [sq_nonneg x]
theorem abs_a0_le (x : ℝ) : |a0 x| ≤ 2 := by
  unfold a0
  rw [abs_of_nonneg (div_nonneg (by norm_num) (den_pos x).le : 0 ≤ 2/den x)]
  exact (div_le_iff₀ (den_pos x)).2 (by linarith [den_ge_one x])
theorem abs_b0_le (x : ℝ) : |b0 x| ≤ 1 := by
  unfold b0
  rw [abs_of_nonneg (div_nonneg (by norm_num) (den_pos x).le : 0 ≤ 1/den x)]
  exact (div_le_iff₀ (den_pos x)).2 (by linarith [den_ge_one x])
theorem abs_u_le (x : ℝ) : |u x| ≤ 1 := by
  unfold u
  rw [abs_div,abs_of_pos (den_pos x)]
  exact (div_le_iff₀ (den_pos x)).2 (by
    rw [one_mul,abs_le]
    unfold den
    constructor <;> nlinarith [sq_nonneg x])

def partialBound (e : ℝ) : ℝ := 16+16*|c e|

theorem partialCoeffX_bound_actual (e δ η X Y : ℝ)
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (i : GI) :
    |partialCoeffX δ η X Y i| ≤ partialBound e := by
  have hAs := abs_a0_le (δ*X)
  have hBs := abs_b0_le (η*Y)
  have hC : 0 ≤ |c e| := abs_nonneg _
  have hX2 : |X|^2 ≤ 1 := by nlinarith [abs_nonneg X]
  have hY2 : |Y|^2 ≤ 1 := by nlinarith [abs_nonneg Y]
  fin_cases i
  · change |(1:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |(0:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |X^2/den (δ*X)|≤partialBound e
    rw [abs_div,abs_pow,abs_of_pos (den_pos (δ*X))]
    have hh : |X|^2/den (δ*X) ≤ 1 :=
      (div_le_iff₀ (den_pos _)).2 (by linarith [den_ge_one (δ*X)])
    unfold partialBound
    linarith
  · change |(0:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |Y*p11 (δ*X) (η*Y)|≤partialBound e
    unfold p11
    simp only [abs_mul,abs_neg]
    have h : |Y| * (|a0 (δ*X)| * |b0 (η*Y)|)≤2 := by
      calc
        _≤(1:ℝ)*(2*1) := by gcongr
        _=_ := by norm_num
    unfold partialBound
    linarith
  · change |Y^2*p12 (δ*X) (η*Y)|≤partialBound e
    unfold p12
    simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    have h : |Y|^2 * (2*|a0 (δ*X)| * |b0 (η*Y)|)≤4 := by
      calc
        _≤(1:ℝ)*(2*2*1) := by gcongr
        _=_ := by norm_num
    unfold partialBound
    linarith
  · change |(0:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith

theorem q11_bound (e x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |q11 e x y| ≤ 2+8*|c e| := by
  have hA := abs_a0_le x
  have hB := abs_b0_le y
  have hU := abs_u_le x
  have hV := abs_u_le y
  unfold q11
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ (1*1*2*1)+(2*|c e| * 1*1*1^2*2^2) := by gcongr
    _ = _ := by ring

theorem q12_bound (e x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |q12 e x y| ≤ 8+16*|c e| := by
  have hA := abs_a0_le x
  have hB := abs_b0_le y
  have hU := abs_u_le x
  unfold q12
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
  calc
    _ ≤ (4*1^2*1*2)+(4*|c e| * 1*1*1^2*2^2) := by gcongr
    _ = _ := by ring

theorem q21_bound (x y : ℝ) : |q21 x y| ≤ 8 := by
  have hA := abs_a0_le x
  have hB := abs_b0_le y
  unfold q21
  simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ ((2:ℝ)*1*2^2) := by gcongr
    _ = _ := by norm_num

theorem partialCoeffY_bound_actual (e δ η X Y : ℝ)
    (hδ : |δ| ≤ 1) (hη : |η| ≤ 1) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (i : GI) :
    |partialCoeffY e δ η X Y i| ≤ partialBound e := by
  have hx : |δ*X| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul hδ hX (abs_nonneg _) zero_le_one).trans (by simp)
  have hy : |η*Y| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul hη hY (abs_nonneg _) zero_le_one).trans (by simp)
  have hC : 0 ≤ |c e| := abs_nonneg _
  have hX2 : |X|^2 ≤ 1 := by nlinarith [abs_nonneg X]
  have hY2 : |Y|^2 ≤ 1 := by nlinarith [abs_nonneg Y]
  fin_cases i
  · change |(0:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |(1:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |(0:ℝ)|≤partialBound e
    unfold partialBound; norm_num; linarith
  · change |Y^2/den (η*Y)|≤partialBound e
    rw [abs_div,abs_pow,abs_of_pos (den_pos (η*Y))]
    have hh : |Y|^2/den (η*Y)≤1 :=
      (div_le_iff₀ (den_pos _)).2 (by linarith [den_ge_one (η*Y)])
    unfold partialBound
    linarith
  · change |X*q11 e (δ*X) (η*Y)|≤partialBound e
    have h := q11_bound e (δ*X) (η*Y) hx hy
    rw [abs_mul]
    calc
      _≤(1:ℝ)*(2+8*|c e|) := by gcongr
      _≤_ := by unfold partialBound; nlinarith
  · change |X*Y*q12 e (δ*X) (η*Y)|≤partialBound e
    have h := q12_bound e (δ*X) (η*Y) hx hy
    simp only [abs_mul]
    calc
      _≤(1:ℝ)*1*(8+16*|c e|) := by gcongr
      _≤_ := by unfold partialBound; nlinarith
  · change |X^2*q21 (δ*X) (η*Y)|≤partialBound e
    have h := q21_bound (δ*X) (η*Y)
    simp only [abs_mul,abs_pow]
    calc
      _≤(1:ℝ)*8 := by gcongr
      _≤_ := by unfold partialBound; nlinarith

theorem finePartialX_bound_uniform (e δ η d X Y : ℝ) (hd : δ ≠ 0)
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    (pick : Fin 5 → GI) (hm : IsMaxFrame e δ η pick)
    (hn : (frameMatrix e δ η pick).det ≠ 0) (i : Fin 5) :
    |frameCoords e δ η pick (d • (partialXLog e (δ*X) (η*Y),(1,0))) i| ≤
      |d/δ| * (7*partialBound e) :=
  finePartialX_bound e δ η d X Y _ hd pick hm hn
    (partialCoeffX_bound_actual e δ η X Y hX hY) i

theorem finePartialY_bound_uniform (e δ η d X Y : ℝ) (hd : η ≠ 0)
    (hδ : |δ| ≤ 1) (hη : |η| ≤ 1) (hX : |X| ≤ 1) (hY : |Y| ≤ 1)
    (pick : Fin 5 → GI) (hm : IsMaxFrame e δ η pick)
    (hn : (frameMatrix e δ η pick).det ≠ 0) (i : Fin 5) :
    |frameCoords e δ η pick (d • (partialYLog e (δ*X) (η*Y),(0,1))) i| ≤
      |d/η| * (7*partialBound e) :=
  finePartialY_bound e δ η d X Y _ hd pick hm hn
    (partialCoeffY_bound_actual e δ η X Y hδ hη hX hY) i

#print axioms partialCoeffX_bound_actual
#print axioms partialCoeffY_bound_actual
#print axioms finePartialX_bound_uniform
#print axioms finePartialY_bound_uniform

#print axioms actual_partialXLog
#print axioms actual_partialYLog
#print axioms actual_left_partialXLog
#print axioms actual_left_partialYLog
#print axioms partialX_graded
#print axioms partialY_graded
#print axioms scaledPartialX
#print axioms scaledPartialY
#print axioms finePartialX_general
#print axioms finePartialY_general
#print axioms finePartialX_bound
#print axioms finePartialY_bound

end WignerPaperISteinStreet
end
