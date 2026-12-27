module
public import Mathlib.Data.List.Induction
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! Finite Cotlar--Stein almost orthogonality in a unital C*-ring,
proved from the two overlapping product pairings and the
self-adjoint norm identity along dyadic powers. No external harmonic
analysis theorem is a proof assumption. This is the final summation
mechanism, separate from obtaining actual pair estimates. -/
noncomputable section
namespace WignerPaperISteinStreet
open scoped BigOperators

section Pairing
variable {R : Type*} [NormedRing R] [NormOneClass R]

def pairBound : List R → ℝ :=
  List.twoStepInduction (motive := fun _ => ℝ) 1 (fun a => ‖a‖)
    (fun a b _ t _ => ‖a*b‖ * t)

omit [NormOneClass R] in
theorem pairBound_step (a b : R) (l : List R) :
    pairBound (a::b::l) = ‖a*b‖ * pairBound l := by
  simp [pairBound]

def edgeNormFrom (a : R) (l : List R) : ℝ :=
  List.rec (motive := fun _ => R → ℝ) (fun _ => 1)
    (fun b _ g x => ‖x*b‖ * g b) l a

def lastNormFrom (a : R) (l : List R) : ℝ :=
  List.rec (motive := fun _ => R → ℝ) (fun x => ‖x‖)
    (fun b _ g _ => g b) l a

omit [NormOneClass R] in
theorem pairBound_nonneg (l : List R) : 0 ≤ pairBound l := by
  induction l using List.twoStepInduction with
  | nil => norm_num [pairBound]
  | singleton a => simpa [pairBound] using norm_nonneg a
  | cons_cons a b l ih _ => rw [pairBound_step]; exact mul_nonneg (norm_nonneg _) ih

theorem norm_prod_le_pairBound (l : List R) : ‖l.prod‖ ≤ pairBound l := by
  induction l using List.twoStepInduction with
  | nil => simp [pairBound]
  | singleton a => simp [pairBound]
  | cons_cons a b l ih _ =>
    rw [pairBound_step]
    change ‖a*(b*l.prod)‖≤‖a*b‖*pairBound l
    rw [←mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [NormOneClass R] in
theorem pairBound_overlap (a : R) (l : List R) :
    pairBound (a::l)*pairBound l = lastNormFrom a l*edgeNormFrom a l := by
  induction l generalizing a with
  | nil => simp [pairBound,lastNormFrom,edgeNormFrom]
  | cons b l ih =>
    rw [pairBound_step]
    change (‖a*b‖*pairBound l)*pairBound (b::l) =
      lastNormFrom b l*(‖a*b‖*edgeNormFrom b l)
    calc
      _ = ‖a*b‖*(pairBound (b::l)*pairBound l) := by ring
      _ = _ := by rw [ih]; ring

/-- Exact two overlapping pairings of any product, not just even words. -/
theorem norm_prod_sq_le_edges (a : R) (l : List R) :
    ‖(a::l).prod‖^2 ≤ ‖a‖*lastNormFrom a l*edgeNormFrom a l := by
  have h1 := norm_prod_le_pairBound (a::l)
  have h2 : ‖(a::l).prod‖ ≤ ‖a‖*pairBound l := by
    change ‖a*l.prod‖≤_
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_prod_le_pairBound l) (norm_nonneg _))
  calc
    _ ≤ pairBound (a::l)*(‖a‖*pairBound l) := by
      rw [sq]
      exact mul_le_mul h1 h2 (norm_nonneg _) (pairBound_nonneg _)
    _ = ‖a‖*(pairBound (a::l)*pairBound l) := by ring
    _ = _ := by rw [pairBound_overlap]; ring

omit [NormOneClass R] in
theorem edgeNormFrom_nonneg_dot (a : R) (l : List R) : 0 ≤ edgeNormFrom a l := by
  induction l generalizing a with
  | nil => norm_num [edgeNormFrom]
  | cons b l ih => exact mul_nonneg (norm_nonneg _) (ih b)

omit [NormOneClass R] in
theorem lastNormFrom_nonneg_dot (a : R) (l : List R) : 0 ≤ lastNormFrom a l := by
  induction l generalizing a with
  | nil => exact norm_nonneg _
  | cons b l ih => exact ih b

end Pairing

section Cotlar
variable {R I : Type*} [NormedRing R] [StarRing R] [CStarRing R] [NormOneClass R]
variable [Fintype I]

def altFactor (T : I→R) (b : Bool) (i : I) : R :=
  if b then star (T i) else T i

def altFactors (T : I→R) (b : Bool) (l : List I) : List R :=
  List.rec (motive := fun _ => Bool → List R) (fun _ => [])
    (fun i _ g c => altFactor T c i :: g (!c)) l b

def altProd (T : I→R) (b : Bool) (l : List I) : R := (altFactors T b l).prod

def edgeWeightFrom (a : I→I→ℝ) (i : I) (l : List I) : ℝ :=
  List.rec (motive := fun _ => I → ℝ) (fun _ => 1) (fun j _ g k => a k j * g j) l i

def pathWeight (a : I→I→ℝ) : List I→ℝ
  | [] => 1
  | i::l => edgeWeightFrom a i l

omit [Fintype I] in
theorem edgeWeight_nonneg (a : I→I→ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (i : I) (l : List I) : 0 ≤ edgeWeightFrom a i l := by
  induction l generalizing i with
  | nil => norm_num [edgeWeightFrom]
  | cons j l ih => exact mul_nonneg (ha i j) (ih j)

omit [NormOneClass R] [Fintype I] in
theorem altFactor_norm (T : I→R) (b : Bool) (i : I) :
    ‖altFactor T b i‖=‖T i‖ := by cases b <;> simp [altFactor,norm_star]

omit [CStarRing R] [NormOneClass R] [Fintype I] in
theorem altFactor_pair_bound (T : I→R) (a : I→I→ℝ)
    (hST : ∀ i j, ‖star (T i)*T j‖ ≤ (a i j)^2)
    (hTS : ∀ i j, ‖T i*star (T j)‖ ≤ (a i j)^2) (b : Bool) (i j : I) :
    ‖altFactor T b i*altFactor T (!b) j‖ ≤ (a i j)^2 := by
  cases b
  · exact hTS i j
  · exact hST i j

theorem lastNorm_altFactors_le (T : I→R) (B : ℝ) (hB : ∀ i, ‖T i‖≤B)
    (b : Bool) (i : I) (l : List I) :
    lastNormFrom (altFactor T b i) (altFactors T (!b) l) ≤ B := by
  induction l generalizing i b with
  | nil => simpa [lastNormFrom,altFactors,altFactor_norm] using hB i
  | cons j l ih =>
    simpa only [altFactors,lastNormFrom] using ih (!b) j

theorem edgeNorm_altFactors_le (T : I→R) (a : I→I→ℝ)
    (ha : ∀ i j,0≤a i j)
    (hST : ∀ i j, ‖star (T i)*T j‖ ≤ (a i j)^2)
    (hTS : ∀ i j, ‖T i*star (T j)‖ ≤ (a i j)^2)
    (b : Bool) (i : I) (l : List I) :
    edgeNormFrom (altFactor T b i) (altFactors T (!b) l) ≤ (edgeWeightFrom a i l)^2 := by
  induction l generalizing i b with
  | nil => simp [edgeNormFrom,altFactors,edgeWeightFrom]
  | cons j l ih =>
    change ‖altFactor T b i*altFactor T (!b) j‖*
        edgeNormFrom (altFactor T (!b) j) (altFactors T (!(!b)) l) ≤
      (a i j*edgeWeightFrom a j l)^2
    rw [mul_pow]
    exact mul_le_mul (altFactor_pair_bound T a hST hTS b i j) (ih (!b) j)
      (edgeNormFrom_nonneg_dot _ _)
      (sq_nonneg _)

theorem altProd_bound (T : I→R) (a : I→I→ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ i, ‖T i‖≤B) (ha : ∀ i j,0≤a i j)
    (hST : ∀ i j, ‖star (T i)*T j‖ ≤ (a i j)^2)
    (hTS : ∀ i j, ‖T i*star (T j)‖ ≤ (a i j)^2)
    (b : Bool) (i : I) (l : List I) :
    ‖altProd T b (i::l)‖ ≤ B*edgeWeightFrom a i l := by
  have h := norm_prod_sq_le_edges (altFactor T b i) (altFactors T (!b) l)
  have hlast := lastNorm_altFactors_le T B hB b i l
  have he := edgeNorm_altFactors_le T a ha hST hTS b i l
  have hlast0 : 0 ≤ lastNormFrom (altFactor T b i) (altFactors T (!b) l) :=
    lastNormFrom_nonneg_dot _ _
  have hedge0 : 0 ≤ edgeNormFrom (altFactor T b i) (altFactors T (!b) l) :=
    edgeNormFrom_nonneg_dot _ _
  have hs : ‖altProd T b (i::l)‖^2 ≤ (B*edgeWeightFrom a i l)^2 := by
    calc
      _ ≤ ‖altFactor T b i‖*lastNormFrom (altFactor T b i) (altFactors T (!b) l)*
          edgeNormFrom (altFactor T b i) (altFactors T (!b) l) := h
      _ ≤ B*B*(edgeWeightFrom a i l)^2 := mul_le_mul
        (mul_le_mul (by simpa [altFactor_norm] using hB i) hlast hlast0 hB0)
        he hedge0 (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq hs (mul_nonneg hB0 (edgeWeight_nonneg a ha i l))

theorem sum_words_cons {F : Type*} [AddCommMonoid F] (n : ℕ) (f : List I→F) :
    (∑ l : Fin (n+1)→I, f (List.ofFn l)) =
      ∑ i : I, ∑ l : Fin n→I, f (i::List.ofFn l) := by
  classical
  let E : (Fin (n+1)→I) ≃ I×(Fin n→I) := (Fin.consEquiv (fun _ : Fin (n+1) => I)).symm
  rw [Fintype.sum_equiv E (fun l => f (List.ofFn l))
      (fun z => f (z.1::List.ofFn z.2)) (by
        intro l
        simp [E,List.ofFn_succ]
        rfl),Fintype.sum_prod_type]

theorem sum_edgeWeight_le (a : I→I→ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (ha : ∀ i j,0≤a i j)
    (hrow : ∀ i, ∑ j : I, a i j≤B) (n : ℕ) (i : I) :
    (∑ l : Fin n→I, edgeWeightFrom a i (List.ofFn l)) ≤ B^n := by
  induction n generalizing i with
  | zero => simp [edgeWeightFrom]
  | succ n ih =>
    rw [sum_words_cons n (edgeWeightFrom a i)]
    simp only [edgeWeightFrom,←Finset.mul_sum]
    calc
      _ ≤ ∑ j : I,a i j*B^n := Finset.sum_le_sum
        (fun j _ => mul_le_mul_of_nonneg_left (ih j) (ha i j))
      _ = (∑ j : I,a i j)*B^n := by rw [Finset.sum_mul]
      _ ≤ B*B^n := mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hB0 _)
      _ = _ := by rw [pow_succ']

theorem sum_pathWeight_le (a : I→I→ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (ha : ∀ i j,0≤a i j)
    (hrow : ∀ i, ∑ j : I,a i j≤B) (n : ℕ) :
    (∑ l : Fin (n+1)→I, pathWeight a (List.ofFn l)) ≤ Fintype.card I*B^n := by
  rw [sum_words_cons n (pathWeight a)]
  simp only [pathWeight]
  calc
    _ ≤ ∑ _ : I,B^n := Finset.sum_le_sum (fun i _ => sum_edgeWeight_le a B hB0 ha hrow n i)
    _ = _ := by simp

def altSumProd (T : I→R) (b : Bool) (n : ℕ) : R :=
  Nat.rec (motive := fun _ => Bool → R) (fun _ => 1)
    (fun _ g c => (∑ i : I,altFactor T c i)*g (!c)) n b

omit [CStarRing R] [NormOneClass R] in
theorem altSumProd_step (T : I→R) (b : Bool) (n : ℕ) :
    altSumProd T b (n+1) = (∑ i : I,altFactor T b i)*altSumProd T (!b) n := rfl

omit [CStarRing R] [NormOneClass R] in
theorem altSumProd_eq_sum (T : I→R) (b : Bool) (n : ℕ) :
    altSumProd T b n = ∑ l : Fin n→I,altProd T b (List.ofFn l) := by
  induction n generalizing b with
  | zero => simp [altSumProd,altProd,altFactors]
  | succ n ih =>
    rw [altSumProd_step,ih,sum_words_cons n (altProd T b)]
    simp only [altProd,altFactors,List.prod_cons,←Finset.mul_sum,Finset.sum_mul]

theorem altSumProd_even (T : I→R) (m : ℕ) :
    altSumProd T true (2*m) = (star (∑ i : I,T i)*(∑ i : I,T i))^m := by
  induction m with
  | zero => simp [altSumProd]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,altSumProd_step,altSumProd_step]
    simp only [Bool.not_true,Bool.not_false]
    rw [ih,pow_succ']
    simp [altFactor,star_sum,mul_assoc]

theorem altSumProd_norm_bound (T : I→R) (a : I→I→ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ i,‖T i‖≤B) (ha : ∀ i j,0≤a i j)
    (hrow : ∀ i, ∑ j : I,a i j≤B)
    (hST : ∀ i j, ‖star (T i)*T j‖ ≤ (a i j)^2)
    (hTS : ∀ i j, ‖T i*star (T j)‖ ≤ (a i j)^2)
    (b : Bool) (n : ℕ) :
    ‖altSumProd T b (n+1)‖ ≤ Fintype.card I*B^(n+1) := by
  rw [altSumProd_eq_sum]
  apply (norm_sum_le _ _).trans
  rw [sum_words_cons n (fun l => ‖altProd T b l‖)]
  calc
    _ ≤ ∑ i : I, ∑ l : Fin n→I, B*edgeWeightFrom a i (List.ofFn l) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
        (fun l _ => altProd_bound T a B hB0 hB ha hST hTS b i (List.ofFn l)))
    _ = B*(∑ l : Fin (n+1)→I,pathWeight a (List.ofFn l)) := by
      rw [sum_words_cons n (pathWeight a)]
      simp [pathWeight,Finset.mul_sum]
    _ ≤ B*(Fintype.card I*B^n) := mul_le_mul_of_nonneg_left
      (sum_pathWeight_le a B hB0 ha hrow n) hB0
    _ = _ := by rw [pow_succ]; ring

/-- Actual finite Cotlar--Stein, including arbitrary selected masks
(take the index type to be the finite selected set). The bound does
not depend on the number of selected terms. -/
theorem finite_cotlar_stein (T : I→R) (a : I→I→ℝ) (A0 : ℝ) (hA0 : 0≤A0)
    (ha : ∀ i j,0≤a i j) (hrow : ∀ i,∑ j : I,a i j≤A0)
    (hST : ∀ i j, ‖star (T i)*T j‖ ≤ (a i j)^2)
    (hTS : ∀ i j, ‖T i*star (T j)‖ ≤ (a i j)^2) :
    ‖∑ i : I,T i‖ ≤ A0 := by
  classical
  let S := ∑ i : I,T i
  by_contra! hc
  change A0<‖S‖ at hc
  let B := (A0+‖S‖)/2
  have hB : 0<B := by dsimp [B]; linarith
  have hAB : A0≤B := by dsimp [B]; linarith
  have hBS : B<‖S‖ := by dsimp [B]; linarith
  have hT (i : I) : ‖T i‖≤B := by
    have hii : a i i ≤ A0 :=
      (Finset.single_le_sum (fun j _ => ha i j) (Finset.mem_univ i)).trans (hrow i)
    have h := hST i i
    rw [CStarRing.norm_star_mul_self,←sq] at h
    exact (le_of_sq_le_sq h (ha i i)).trans (hii.trans hAB)
  have hall (n : ℕ) : ‖S‖^(2*2^n) ≤ Fintype.card I*B^(2*2^n) := by
    have h := altSumProd_norm_bound T a B hB.le hT ha
      (fun i => (hrow i).trans hAB) hST hTS true (2*2^n-1)
    have hn : 0<2*2^n := by positivity
    rw [Nat.sub_add_cancel (Nat.one_le_of_lt hn),altSumProd_even] at h
    have hSA : IsSelfAdjoint (star S*S) := IsSelfAdjoint.star_mul_self S
    rw [hSA.norm_pow_two_pow,CStarRing.norm_star_mul_self,←sq,←pow_mul] at h
    exact h
  let q := ‖S‖/B
  have hq : 1<q := (one_lt_div hB).mpr hBS
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Fintype.card I:ℝ) hq
  have hn2 : n≤2*2^n := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^n := pow_pos (by decide) n
      omega
  have hpow := (pow_le_pow_right₀ hq.le hn2)
  have hqbound : q^(2*2^n)≤Fintype.card I := by
    dsimp [q]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hB _)).mpr (hall n)
  exact (not_lt_of_ge (hpow.trans hqbound)) hn

#print axioms edgeNormFrom_nonneg_dot
#print axioms lastNormFrom_nonneg_dot
#print axioms norm_prod_sq_le_edges
#print axioms altProd_bound
#print axioms sum_edgeWeight_le
#print axioms altSumProd_norm_bound
#print axioms finite_cotlar_stein

end Cotlar
end WignerPaperISteinStreet
end
