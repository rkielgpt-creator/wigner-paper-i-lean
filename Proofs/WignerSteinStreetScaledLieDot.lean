module
public import WignerSteinStreetRadialDerivativeDot
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! The finite scaled Lie algebra for the actual opposing-shear
symmetric Cayley surface with two adjoined translation characters.
No Carnot--Carathéodory or scalar boundedness result is postulated.
All seven generators and their formal degrees are explicit. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators

abbrev GI := Fin 7
def gen (e : ℝ) (i : GI) : Aug :=
  ![X1 e,Y1 e,X3 e,Y3 e,C11 e,C12 e,C21 e] i
def degree (i : GI) : ℕ×ℕ :=
  ![(1,0),(0,1),(3,0),(0,3),(1,1),(1,2),(2,1)] i

def upperCoeff (e : ℝ) (i j : ℕ) (k : GI) : ℝ :=
  match i,j with
  | 0,1 => (if k = 4 then 4 else 0)
  | 0,3 => (if k = 4 then -4 else 0)
  | 0,4 => (if k = 6 then -8 else 0)
  | 0,5 => (if k = 4 then 2*c e else 0)
  | 0,6 => (if k = 4 then 2 else 0)
  | 1,2 => (if k = 4 then 4 else 0)
  | 1,4 => (if k = 5 then 8 else 0)
  | 1,5 => (if k = 4 then -2 else 0)
  | 1,6 => (if k = 4 then -2*c e else 0)
  | 2,3 => (if k = 4 then 4 else 0)
  | 2,4 => (if k = 6 then 8 else 0)
  | 2,5 => (if k = 4 then -2*c e else 0)
  | 2,6 => (if k = 4 then -2 else 0)
  | 3,4 => (if k = 5 then -8 else 0)
  | 3,5 => (if k = 4 then 2 else 0)
  | 3,6 => (if k = 4 then 2*c e else 0)
  | 4,5 => (if k = 5 then -4*c e else 0) + (if k = 6 then 4 else 0)
  | 4,6 => (if k = 5 then -4 else 0) + (if k = 6 then 4*c e else 0)
  | 5,6 => (if k = 4 then 1-(c e)^2 else 0)
  | _,_ => 0

def coeff (e : ℝ) (i j k : GI) : ℝ :=
  if i < j then upperCoeff e i.val j.val k else -upperCoeff e j.val i.val k

theorem degree_support (e : ℝ) (i j k : GI) (h : coeff e i j k ≠ 0) :
    (degree k).1 ≤ (degree i).1+(degree j).1 ∧
    (degree k).2 ≤ (degree i).2+(degree j).2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [coeff,upperCoeff,degree] at h <;> norm_num [degree]

/-! The table uses the three symbolic matrix coordinates A,B,Z.
Only the seven tiny scalar rows are enumerated; no repeated
concrete 2×2 matrix expansion for each of the forty-nine pairs. -/
def genABCdot (e:ℝ) (i:GI) : ℝ×ℝ×ℝ :=
  ![(2,0,0),(0,2,0),(-2,0,0),(0,-2,0),(0,0,1),(1,c e,0),(c e,1,0)] i

def bracketZCoefDot (q r:ℝ×ℝ×ℝ) : ℝ := q.1*r.2.1-q.2.1*r.1
def bracketDCoefDot (q r:ℝ×ℝ×ℝ) : ℝ := 4*(q.2.1*r.2.2-q.2.2*r.2.1)
def bracketECoefDot (q r:ℝ×ℝ×ℝ) : ℝ := -4*(q.1*r.2.2-q.2.2*r.1)

theorem genABC_matrix_dot (e:ℝ) (i:GI) :
    (gen e i).1=(genABCdot e i).1 • A e+
      (genABCdot e i).2.1 • B e+(genABCdot e i).2.2 • Z e := by
  fin_cases i <;>
    simp [gen,genABCdot,X1,Y1,X3,Y3,C11_eq,C12_eq,C21_eq,D,E]
  module

theorem bracket_add_left_dot (U V W:M) :
    bracket (U+V) W=bracket U W+bracket V W := by
  simp [bracket,add_mul,mul_add]
  abel

theorem bracket_add_right_dot (U V W:M) :
    bracket U (V+W)=bracket U V+bracket U W := by
  simp [bracket,add_mul,mul_add]
  abel

theorem bracket_smul_left_dot (r:ℝ) (U V:M) :
    bracket (r•U) V=r•bracket U V := by
  simp [bracket,smul_sub]

theorem bracket_smul_right_dot (r:ℝ) (U V:M) :
    bracket U (r•V)=r•bracket U V := by
  simp [bracket,smul_sub]

theorem bracket_flip_dot (U V:M) : bracket V U= -bracket U V := by
  simp [bracket,neg_sub]

theorem bracket_self_dot (U:M) : bracket U U=0 := by simp [bracket]

theorem bracket_ABC_dot (e:ℝ) (q r:ℝ×ℝ×ℝ) :
    bracket (q.1•A e+q.2.1•B e+q.2.2•Z e)
      (r.1•A e+r.2.1•B e+r.2.2•Z e)=
      bracketZCoefDot q r • Z e+bracketDCoefDot q r • D e+
        bracketECoefDot q r • E e := by
  have hBA:bracket (B e) (A e)= -Z e:=bracket_flip_dot _ _
  have hZA:bracket (Z e) (A e)= (4:ℝ)•E e:=by
    rw [bracket_flip_dot (A e) (Z e),AZ,←neg_smul]
    norm_num
  have hZB:bracket (Z e) (B e)=(-4:ℝ)•D e:=by
    rw [bracket_flip_dot (B e) (Z e),BZ,←neg_smul]
  simp only [bracket_add_left_dot,bracket_add_right_dot,bracket_smul_left_dot,
    bracket_smul_right_dot,bracket_self_dot,show bracket (A e) (B e)=Z e from rfl,
    hBA,hZA,hZB,AZ,BZ,smul_zero,zero_add,add_zero,smul_smul,smul_neg,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]
  module

def scalarBracketTableDot (e:ℝ) (i j:GI) : Prop :=
  coeff e i j 0=0∧coeff e i j 1=0∧coeff e i j 2=0∧coeff e i j 3=0∧
  coeff e i j 4=bracketZCoefDot (genABCdot e i) (genABCdot e j)∧
  coeff e i j 5=bracketDCoefDot (genABCdot e i) (genABCdot e j)∧
  coeff e i j 6=bracketECoefDot (genABCdot e i) (genABCdot e j)

theorem scalarBracket_row0_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 0 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]

theorem scalarBracket_row1_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 1 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]

theorem scalarBracket_row2_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 2 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]

theorem scalarBracket_row3_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 3 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]

theorem scalarBracket_row4_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 4 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot]

theorem scalarBracket_row5_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 5 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot] <;> ring

theorem scalarBracket_row6_dot (e:ℝ) (j:GI) : scalarBracketTableDot e 6 j := by
  fin_cases j <;> norm_num [scalarBracketTableDot,coeff,upperCoeff,genABCdot,
    bracketZCoefDot,bracketDCoefDot,bracketECoefDot] <;> ring

theorem scalarBracket_table_dot (e:ℝ) (i j:GI) : scalarBracketTableDot e i j := by
  fin_cases i
  · exact scalarBracket_row0_dot e j
  · exact scalarBracket_row1_dot e j
  · exact scalarBracket_row2_dot e j
  · exact scalarBracket_row3_dot e j
  · exact scalarBracket_row4_dot e j
  · exact scalarBracket_row5_dot e j
  · exact scalarBracket_row6_dot e j

theorem coeff_sum_gen_dot (e:ℝ) (i j:GI) :
    (∑ k:GI,coeff e i j k • gen e k)=
      (bracketZCoefDot (genABCdot e i) (genABCdot e j) • Z e+
        bracketDCoefDot (genABCdot e i) (genABCdot e j) • D e+
        bracketECoefDot (genABCdot e i) (genABCdot e j) • E e,(0,0)) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=scalarBracket_table_dot e i j
  simp [Fin.sum_univ_succ,h0,h1,h2,h3,h4,h5,h6,gen,C11_eq,C12_eq,C21_eq,add_assoc]

/-- Exact actual original seven-generator bracket table, obtained
from symbolic bilinearity and independently checked scalar rows. -/
theorem bracket_table (e : ℝ) (i j : GI) :
    augBracket (gen e i) (gen e j) = ∑ k : GI, coeff e i j k • gen e k := by
  rw [coeff_sum_gen_dot]
  apply Prod.ext
  · change bracket (gen e i).1 (gen e j).1=_
    rw [genABC_matrix_dot,genABC_matrix_dot,bracket_ABC_dot]
  · rfl

def scaledGen (e δ η : ℝ) (i : GI) : Aug :=
  (δ^(degree i).1 * η^(degree i).2) • gen e i

def scaledCoeff (e δ η : ℝ) (i j k : GI) : ℝ :=
  coeff e i j k *
    δ^((degree i).1+(degree j).1-(degree k).1) *
    η^((degree i).2+(degree j).2-(degree k).2)

theorem augBracket_smul (s t : ℝ) (V W : Aug) :
    augBracket (s • V) (t • W) = (s*t) • augBracket V W := by
  apply Prod.ext
  · change bracket (s • V.1) (t • W.1) = (s*t) • bracket V.1 W.1
    simp only [bracket,smul_mul_smul,smul_sub,mul_comm]
  · simp [augBracket]

theorem scaled_bracket_table (e δ η : ℝ) (i j : GI) :
    augBracket (scaledGen e δ η i) (scaledGen e δ η j) =
      ∑ k : GI, scaledCoeff e δ η i j k • scaledGen e δ η k := by
  simp only [scaledGen,augBracket_smul,bracket_table,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul,scaledCoeff]
  by_cases hz : coeff e i j k = 0
  · simp [hz]
  · have h := degree_support e i j k hz
    congr 1
    have hδ : (degree i).1+(degree j).1-(degree k).1+(degree k).1 =
        (degree i).1+(degree j).1 := Nat.sub_add_cancel h.1
    have hη : (degree i).2+(degree j).2-(degree k).2+(degree k).2 =
        (degree i).2+(degree j).2 := Nat.sub_add_cancel h.2
    have hd : δ^((degree i).1+(degree j).1-(degree k).1)*δ^(degree k).1 =
        δ^((degree i).1+(degree j).1) := by rw [←pow_add,hδ]
    have he : η^((degree i).2+(degree j).2-(degree k).2)*η^(degree k).2 =
        η^((degree i).2+(degree j).2) := by rw [←pow_add,hη]
    calc
      _ = coeff e i j k * δ^((degree i).1+(degree j).1) *
          η^((degree i).2+(degree j).2) := by rw [pow_add,pow_add]; ring
      _ = coeff e i j k * (δ^((degree i).1+(degree j).1-(degree k).1)*δ^(degree k).1)*
          (η^((degree i).2+(degree j).2-(degree k).2)*η^(degree k).2) := by rw [hd,he]
      _ = _ := by ring

theorem scaledCoeff_abs (e δ η : ℝ) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hη : η ∈ Set.Icc (0:ℝ) 1) (i j k : GI) :
    |scaledCoeff e δ η i j k| ≤ |coeff e i j k| := by
  have hd : ∀ n : ℕ, |δ^n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg hδ.1 _)]
    exact pow_le_one₀ hδ.1 hδ.2
  have he : ∀ n : ℕ, |η^n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg hη.1 _)]
    exact pow_le_one₀ hη.1 hη.2
  simp only [scaledCoeff,abs_mul]
  apply (mul_le_of_le_one_right (by positivity) (he _)).trans
  exact mul_le_of_le_one_right (abs_nonneg _) (hd _)

theorem uniform_scaled_bracket (e : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ η : ℝ, δ ∈ Set.Icc (0:ℝ) 1 →
      η ∈ Set.Icc (0:ℝ) 1 → ∀ i j k : GI, |scaledCoeff e δ η i j k| ≤ K := by
  let K : ℝ := ∑ i : GI, ∑ j : GI, ∑ k : GI, |coeff e i j k|
  refine ⟨K,by unfold K; positivity,?_⟩
  intro δ η hδ hη i j k
  apply (scaledCoeff_abs e δ η hδ hη i j k).trans
  calc
    _ ≤ ∑ l : GI, |coeff e i j l| := Finset.single_le_sum (fun l _ => abs_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ r : GI, ∑ l : GI, |coeff e i r l| :=
      Finset.single_le_sum (f:=fun r:GI=>∑ l:GI,|coeff e i r l|)
        (fun r _=>by positivity) (Finset.mem_univ j)
    _ ≤ K := by
      change (∑ r:GI,∑ l:GI,|coeff e i r l|)≤∑ x:GI,∑ r:GI,∑ l:GI,|coeff e x r l|
      exact Finset.single_le_sum (f:=fun x:GI=>∑ r:GI,∑ l:GI,|coeff e x r l|)
        (fun x _=>by positivity) (Finset.mem_univ i)

#print axioms degree_support
#print axioms genABC_matrix_dot
#print axioms bracket_ABC_dot
#print axioms scalarBracket_row0_dot
#print axioms scalarBracket_row1_dot
#print axioms scalarBracket_row2_dot
#print axioms scalarBracket_row3_dot
#print axioms scalarBracket_row4_dot
#print axioms scalarBracket_row5_dot
#print axioms scalarBracket_row6_dot
#print axioms scalarBracket_table_dot
#print axioms coeff_sum_gen_dot
#print axioms bracket_table
#print axioms augBracket_smul
#print axioms scaled_bracket_table
#print axioms scaledCoeff_abs
#print axioms uniform_scaled_bracket
end WignerPaperISteinStreet
end
