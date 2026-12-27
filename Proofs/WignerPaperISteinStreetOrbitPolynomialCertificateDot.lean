module

public import WignerSupplementPureBigradedBracketWordsDot
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

variable {I J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite noncommutative operator polynomial certificate: a continuous
operation which preserves every subspace invariant under its input
operators. The constructors below cover the actual reverse-adjoint
coefficient recurrence and Jacobi commutator polynomials. -/
structure OrbitOperatorPolynomialDot (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : (I → E →L[ℝ] E) → (E →L[ℝ] E)
  continuous_eval : Continuous eval
  preserves : ∀ (a : I → E →L[ℝ] E) (H : Submodule ℝ E),
    (∀ i x, x ∈ H → a i x ∈ H) → ∀ x, x ∈ H → eval a x ∈ H

def orbitOpAtomDot (i : I) : OrbitOperatorPolynomialDot I E where
  eval := fun a => a i
  continuous_eval := continuous_apply i
  preserves := fun _ _ h x hx => h i x hx

def orbitOpZeroDot : OrbitOperatorPolynomialDot I E where
  eval := fun _ => 0
  continuous_eval := continuous_const
  preserves := by
    intro a H h x hx
    exact H.zero_mem

def orbitOpOneDot : OrbitOperatorPolynomialDot I E where
  eval := fun _ => 1
  continuous_eval := continuous_const
  preserves := by
    intro a H h x hx
    exact hx

def orbitOpAddDot (P Q : OrbitOperatorPolynomialDot I E) : OrbitOperatorPolynomialDot I E where
  eval := fun a => P.eval a + Q.eval a
  continuous_eval := P.continuous_eval.add Q.continuous_eval
  preserves := by
    intro a H h x hx
    exact H.add_mem (P.preserves a H h x hx) (Q.preserves a H h x hx)

def orbitOpSubDot (P Q : OrbitOperatorPolynomialDot I E) : OrbitOperatorPolynomialDot I E where
  eval := fun a => P.eval a - Q.eval a
  continuous_eval := P.continuous_eval.sub Q.continuous_eval
  preserves := by
    intro a H h x hx
    exact H.sub_mem (P.preserves a H h x hx) (Q.preserves a H h x hx)

def orbitOpSmulDot (c : ℝ) (P : OrbitOperatorPolynomialDot I E) : OrbitOperatorPolynomialDot I E where
  eval := fun a => c • P.eval a
  continuous_eval := by
    have hc : Continuous (fun _ : I → E →L[ℝ] E => c) := continuous_const
    simpa only [Pi.smul_def'] using hc.smul P.continuous_eval
  preserves := by
    intro a H h x hx
    exact H.smul_mem c (P.preserves a H h x hx)

def orbitOpMulDot (P Q : OrbitOperatorPolynomialDot I E) : OrbitOperatorPolynomialDot I E where
  eval := fun a => P.eval a * Q.eval a
  continuous_eval := P.continuous_eval.mul Q.continuous_eval
  preserves := by
    intro a H h x hx
    exact P.preserves a H h (Q.eval a x) (Q.preserves a H h x hx)

def orbitOpSumDot {T : Type*} (s : Finset T) (P : T → OrbitOperatorPolynomialDot I E) :
    OrbitOperatorPolynomialDot I E where
  eval := fun a => ∑ t ∈ s, (P t).eval a
  continuous_eval := continuous_finsetSum s (fun t _ => (P t).continuous_eval)
  preserves := by
    intro a H h x hx
    have heq : (∑ t ∈ s, (P t).eval a) x = ∑ t ∈ s, (P t).eval a x := by
      exact map_sum (ContinuousLinearMap.apply ℝ E x) (fun t => (P t).eval a) s
    rw [heq]
    exact H.sum_mem (fun t _ => (P t).preserves a H h x hx)

/-- A vector polynomial uses only input vectors, scalars and operator
polynomials. Its value therefore belongs to any invariant subspace
containing the original vectors. -/
structure OrbitVectorPolynomialDot (I J E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : ((I → E →L[ℝ] E) × (J → E)) → E
  continuous_eval : Continuous eval
  mem_of_invariant : ∀ (a : I → E →L[ℝ] E) (v : J → E) (H : Submodule ℝ E),
    (∀ i x, x ∈ H → a i x ∈ H) → (∀ j, v j ∈ H) → eval (a,v) ∈ H

def orbitVecAtomDot (j : J) : OrbitVectorPolynomialDot I J E where
  eval := fun p => p.2 j
  continuous_eval := (continuous_apply j).comp continuous_snd
  mem_of_invariant := fun _ _ _ _ hv => hv j

def orbitVecAddDot (P Q : OrbitVectorPolynomialDot I J E) : OrbitVectorPolynomialDot I J E where
  eval := fun p => P.eval p + Q.eval p
  continuous_eval := P.continuous_eval.add Q.continuous_eval
  mem_of_invariant := fun a v H ha hv =>
    H.add_mem (P.mem_of_invariant a v H ha hv) (Q.mem_of_invariant a v H ha hv)

def orbitVecSmulDot (c : ℝ) (P : OrbitVectorPolynomialDot I J E) :
    OrbitVectorPolynomialDot I J E where
  eval := fun p => c • P.eval p
  continuous_eval := continuous_const.smul P.continuous_eval
  mem_of_invariant := fun a v H ha hv => H.smul_mem _ (P.mem_of_invariant a v H ha hv)

def orbitVecApplyDot (P : OrbitOperatorPolynomialDot I E)
    (Q : OrbitVectorPolynomialDot I J E) : OrbitVectorPolynomialDot I J E where
  eval := fun p => P.eval p.1 (Q.eval p)
  continuous_eval := by
    have hP : Continuous (fun p : (I → E →L[ℝ] E) × (J → E) => P.eval p.1) :=
      P.continuous_eval.comp continuous_fst
    exact hP.clm_apply Q.continuous_eval
  mem_of_invariant := fun a v H ha hv =>
    P.preserves a H ha _ (Q.mem_of_invariant a v H ha hv)

/-- Isolate the last summand of the actual ordinary radial adjoint ODE.
Here B(n) is the actual ad of the n-th radial body coefficient. This
algebraic reversal does not construct or assume a limiting subgroup. -/
theorem actual_ad_coeff_reverse_recurrence_dot
    (A B : ℕ → E →L[ℝ] E) (hA0 : ∀ x, A 0 x = x)
    (hODE : ∀ n : ℕ, ∀ x : E, (n:ℝ) • A n x =
      -(∑ k ∈ Finset.range (n+1), B k (A (n-k) x))) (n : ℕ) :
    B n = -(n:ℝ) • A n - ∑ k : Fin n, B k.val * A (n-k.val) := by
  ext x
  have h := hODE n x
  rw [Finset.sum_range_succ,Nat.sub_self,hA0] at h
  change B n x = (-(n:ℝ)) • A n x - (∑ k : Fin n, B k.val * A (n-k.val)) x
  have heq : (∑ k : Fin n, B k.val * A (n-k.val)) x =
      ∑ k : Fin n, B k.val (A (n-k.val) x) := by
    exact map_sum (ContinuousLinearMap.apply ℝ E x)
      (fun k : Fin n => B k.val * A (n-k.val)) Finset.univ
  have hRange : (∑ k : Fin n, B k.val (A (n-k.val) x)) =
      ∑ k ∈ Finset.range n, B k (A (n-k) x) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => B k (A (n-k) x)) n
  rw [neg_smul,heq,hRange,h]
  abel

/-- Every needed finite actual ad coefficient is one fixed operator
polynomial in the chosen actual ordinary adjoint coefficients. The
expression is independent of p and uses no parameterwise division. -/
theorem actual_ad_coeff_operator_polynomial_dot {P : Type*}
    (K : Set P) (a : P → I → E →L[ℝ] E)
    (A B : P → ℕ → E →L[ℝ] E) (pick : ℕ → I) (N : ℕ)
    (hPick : ∀ p ∈ K, ∀ n ≤ N, A p n = a p (pick n))
    (hB0 : ∀ p ∈ K, B p 0 = 0)
    (hRec : ∀ p ∈ K, ∀ n ≤ N, 0 < n →
      B p n = -(n:ℝ) • A p n - ∑ k : Fin n, B p k.val * A p (n-k.val)) :
    ∀ n ≤ N, ∃ C : OrbitOperatorPolynomialDot I E,
      ∀ p ∈ K, C.eval (a p) = B p n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst n
      exact ⟨orbitOpZeroDot,fun p hp => (hB0 p hp).symm⟩
    · have hsmall : ∀ k : Fin n, ∃ C : OrbitOperatorPolynomialDot I E,
          ∀ p ∈ K, C.eval (a p) = B p k.val := by
        intro k
        exact ih k.val k.isLt (le_trans (Nat.le_of_lt k.isLt) hn)
      let Ck (k : Fin n) := Classical.choose (hsmall k)
      have hCk (k : Fin n) : ∀ p ∈ K, (Ck k).eval (a p) = B p k.val :=
        Classical.choose_spec (hsmall k)
      let T (k : Fin n) := orbitOpMulDot (Ck k) (orbitOpAtomDot (pick (n-k.val)))
      refine ⟨orbitOpSubDot (orbitOpSmulDot (-(n:ℝ)) (orbitOpAtomDot (pick n)))
        (orbitOpSumDot Finset.univ T),?_⟩
      intro p hp
      simp only [orbitOpSubDot,orbitOpSmulDot,orbitOpAtomDot,orbitOpSumDot,T,orbitOpMulDot]
      rw [←hPick p hp n hn,hRec p hp n hn (Nat.pos_of_ne_zero h0)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [hCk k p hp,←hPick p hp (n-k.val) (le_trans (Nat.sub_le _ _) hn)]

/-- Literal pure finite Lie bracket words become vector polynomials and
ad-operator polynomials in the actual finite input coefficients.
The commutator identity used is precisely Jacobi for ad, stated in the
actual chosen generated coordinates. -/
theorem actual_pure_word_polynomial_certificates_dot {P : Type*}
    (K : Set P) (a : P → I → E →L[ℝ] E) (v : P → J → E)
    (B : P → E →ₗ[ℝ] E →ₗ[ℝ] E) (ad : P → E → (E →L[ℝ] E))
    (X Y : P → ℕ → E) (N : ℕ)
    (happly : ∀ p ∈ K, ∀ x y, ad p x y = B p x y)
    (hComm : ∀ p ∈ K, ∀ x y,
      ad p (B p x y) = ad p x * ad p y - ad p y * ad p x)
    (hX : ∀ n ≤ N, ∃ O : OrbitOperatorPolynomialDot I E,
      ∃ V : OrbitVectorPolynomialDot I J E,
        (∀ p ∈ K, O.eval (a p) = ad p (X p n)) ∧ (∀ p ∈ K, V.eval (a p,v p) = X p n))
    (hY : ∀ n ≤ N, ∃ O : OrbitOperatorPolynomialDot I E,
      ∃ V : OrbitVectorPolynomialDot I J E,
        (∀ p ∈ K, O.eval (a p) = ad p (Y p n)) ∧ (∀ p ∈ K, V.eval (a p,v p) = Y p n))
    (w : PureBigradedBracketWordDot)
    (hw : (pureWordDegreeDot w).1 + (pureWordDegreeDot w).2 ≤ N) :
    ∃ O : OrbitOperatorPolynomialDot I E, ∃ V : OrbitVectorPolynomialDot I J E,
      (∀ p ∈ K, O.eval (a p) = ad p (pureWordEvalDot (B p) (X p) (Y p) w)) ∧
      (∀ p ∈ K, V.eval (a p,v p) = pureWordEvalDot (B p) (X p) (Y p) w) := by
  induction w with
  | first n =>
    exact hX (n+1) (by simpa [pureWordDegreeDot] using hw)
  | second n =>
    exact hY (n+1) (by simpa [pureWordDegreeDot] using hw)
  | bracket l r ihl ihr =>
    have hsum : ((pureWordDegreeDot l).1+(pureWordDegreeDot r).1) +
        ((pureWordDegreeDot l).2+(pureWordDegreeDot r).2) ≤ N := hw
    have hl : (pureWordDegreeDot l).1+(pureWordDegreeDot l).2 ≤ N := by omega
    have hr : (pureWordDegreeDot r).1+(pureWordDegreeDot r).2 ≤ N := by omega
    obtain ⟨OL,VL,hOL,hVL⟩ := ihl hl
    obtain ⟨OR,VR,hOR,hVR⟩ := ihr hr
    refine ⟨orbitOpSubDot (orbitOpMulDot OL OR) (orbitOpMulDot OR OL),
      orbitVecApplyDot OL VR,?_,?_⟩
    · intro p hp
      change OL.eval (a p) * OR.eval (a p) - OR.eval (a p) * OL.eval (a p) =
        ad p (B p (pureWordEvalDot (B p) (X p) (Y p) l)
          (pureWordEvalDot (B p) (X p) (Y p) r))
      rw [hOL p hp,hOR p hp,hComm p hp]
    · intro p hp
      change OL.eval (a p) (VR.eval (a p,v p)) =
        B p (pureWordEvalDot (B p) (X p) (Y p) l) (pureWordEvalDot (B p) (X p) (Y p) r)
      rw [hOL p hp,hVR p hp,happly p hp]

#print axioms actual_ad_coeff_reverse_recurrence_dot
#print axioms actual_ad_coeff_operator_polynomial_dot
#print axioms actual_pure_word_polynomial_certificates_dot

end Wigner.SupplementPV.AnalyticWordControlDot
