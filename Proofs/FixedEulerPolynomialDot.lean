module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic
@[expose] public section

/-! Wigner Paper I, intersections supplement Lemma 1.4 (fc:finite).
Exact triangular polynomial argument. Source-only until native replay.
The absolute-value detector corrects the harmless reversed sign of
the last signed display on PDF p.54; the mathematical conclusion is
unchanged. No other fixed-count result is claimed here. -/

namespace WignerPaperIFixedEuler
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

abbrev P:=Polynomial ℝ

def qMiddle (p:P):P:=C 2*p+p.derivative*X
def qStep (p:P):P:=C (-2)*qMiddle p+C 2*(qMiddle p*X)
/-- The same finite polynomial recurrence, directly through the kernel recursor.
This avoids an additional compiler-generated partial recursion implementation. -/
def q : Nat→P :=
  Nat.rec (motive := fun _ => P) (C 4*X-C 3) (fun _ p => qStep p)

theorem q_rec_zero : q 0 = C 4*X-C 3 := rfl

theorem q_rec_succ (j:Nat) : q (j+1) = qStep (q j) := rfl

/-- The recurrence has exactly one solution, so this direct kernel
representation is extensionally equal to any implementation of the
original zero and successor equations. -/
theorem q_rec_unique (f:Nat→P) (h0:f 0=C 4*X-C 3)
    (hs:∀ j,f (j+1)=qStep (f j)): f=q:=by
  funext j
  induction j with
  | zero=>exact h0.trans q_rec_zero.symm
  | succ j ih=>rw [hs,q_rec_succ,ih]

def coeffBound (p:P) (B:ℝ):Prop:=∀ n,|p.coeff n|≤B

theorem qMiddle_coeff (p:P) (n:Nat):
    (qMiddle p).coeff n=((n:ℝ)+2)*p.coeff n:=by
  cases n with
  | zero=>simp [qMiddle]
  | succ n=>
    simp only [qMiddle,coeff_add,coeff_C_mul,coeff_mul_X,coeff_derivative,Nat.cast_succ]
    ring

theorem qStep_coeff_zero (p:P):(qStep p).coeff 0= -4*p.coeff 0:=by
  simp only [qStep,coeff_add,coeff_C_mul,coeff_mul_X_zero,qMiddle_coeff,Nat.cast_zero]
  ring

theorem qStep_coeff_succ (p:P) (n:Nat):
    (qStep p).coeff (n+1)=
      -2*((n:ℝ)+3)*p.coeff (n+1)+2*((n:ℝ)+2)*p.coeff n:=by
  simp only [qStep,coeff_add,coeff_C_mul,coeff_mul_X,qMiddle_coeff,Nat.cast_add,Nat.cast_one]
  ring

/-- Coefficients strictly above a bound vanish iff the polynomial
has no degree beyond the bound (zero polynomial included). -/
theorem natDegree_le_of_coeff_zero {p:P} {d:Nat}
    (h:∀ n>d,p.coeff n=0):p.natDegree≤d:=by
  by_contra h'
  have hd:d<p.natDegree:=by omega
  have hp:p≠0:=by
    intro hp
    subst p
    rw [natDegree_zero] at hd
    omega
  have hz:p.coeff p.natDegree=0:=h _ hd
  exact (leadingCoeff_ne_zero.mpr hp) hz

theorem qStep_degree_le (p:P) {d:Nat} (hp:p.natDegree≤d):
    (qStep p).natDegree≤d+1:=by
  apply natDegree_le_of_coeff_zero
  intro k hk
  cases k with
  | zero=>omega
  | succ n=>
    rw [qStep_coeff_succ,coeff_eq_zero_of_natDegree_lt (show p.natDegree<n+1 by omega),
      coeff_eq_zero_of_natDegree_lt (show p.natDegree<n by omega)]
    ring

theorem qStep_top_coeff (p:P) {d:Nat} (hp:p.natDegree≤d):
    (qStep p).coeff (d+1)=2*((d:ℝ)+2)*p.coeff d:=by
  rw [qStep_coeff_succ,coeff_eq_zero_of_natDegree_lt (show p.natDegree<d+1 by omega)]
  ring

theorem q_zero_coeff (n:Nat):
    (q 0).coeff n=if n=1 then 4 else if n=0 then -3 else 0:=by
  cases n with
  | zero=>simp [q_rec_zero]
  | succ n=>cases n <;> simp [q_rec_zero]

theorem q_degree_and_top (j:Nat):
    (q j).natDegree=j+1 ∧ 1≤(q j).coeff (j+1):=by
  induction j with
  | zero=>
    have h:(q 0).natDegree≤1:=by
      apply natDegree_le_of_coeff_zero
      intro n hn
      rw [q_zero_coeff]
      simp [show n≠1 by omega,show n≠0 by omega]
    have hc:(q 0).coeff 1=4:=by rw [q_zero_coeff];norm_num
    exact ⟨natDegree_eq_of_le_of_coeff_ne_zero h (by rw [hc];norm_num),by rw [hc];norm_num⟩
  | succ j ih=>
    have hd:=qStep_degree_le (q j) ih.1.le
    have ht:=qStep_top_coeff (q j) ih.1.le
    have htop:1≤(qStep (q j)).coeff (j+1+1):=by
      rw [ht]
      have hj:0≤(j:ℝ):=by positivity
      nlinarith [ih.2,mul_nonneg hj (sub_nonneg.mpr ih.2)]
    exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hd (ne_of_gt (lt_of_lt_of_le zero_lt_one htop)),htop⟩

theorem qStep_eval (p:P) (u:ℝ):
    (qStep p).eval u= -2*(1-u)*(2*p.eval u+u*p.derivative.eval u):=by
  simp [qStep,qMiddle]
  ring

theorem coeffBound_zero_of_degree {p:P} {d k:Nat} (h:p.natDegree≤d) (hk:d<k):
    |p.coeff k|=0:=by rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hk),abs_zero]

theorem coeffBound_mono {p:P} {B C:ℝ} (h:coeffBound p B) (hc:B≤C):
    coeffBound p C:=fun n=>(h n).trans hc

theorem coeffBound_C_mul {p:P} {B a:ℝ} (h:coeffBound p B):
    coeffBound (C a*p) (|a| * B):=by
  intro n
  rw [coeff_C_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg _)

theorem coeffBound_sub {p r:P} {B D:ℝ} (hp:coeffBound p B) (hr:coeffBound r D):
    coeffBound (p-r) (B+D):=by
  intro n
  rw [coeff_sub]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hp n) (hr n))

theorem coeffBound_qStep {p:P} {d:Nat} {B:ℝ}
    (hp:p.natDegree≤d) (hB:0≤B) (h:coeffBound p B):
    coeffBound (qStep p) (4*((d:ℝ)+3)*B):=by
  intro k
  cases k with
  | zero=>
    rw [qStep_coeff_zero,abs_mul,abs_of_nonpos (by norm_num : (-4:ℝ)≤0)]
    have hd:0≤(d:ℝ):=by positivity
    nlinarith [h 0,mul_nonneg hd hB]
  | succ k=>
    by_cases hk:k≤d
    · rw [qStep_coeff_succ]
      have ha:0≤2*((k:ℝ)+3):=by positivity
      have hb:0≤2*((k:ℝ)+2):=by positivity
      have hc:(k:ℝ)≤(d:ℝ):=by exact_mod_cast hk
      calc
        _≤|-2*((k:ℝ)+3)*p.coeff (k+1)|+|2*((k:ℝ)+2)*p.coeff k|:=abs_add_le _ _
        _=(2*((k:ℝ)+3))*|p.coeff (k+1)| + (2*((k:ℝ)+2))*|p.coeff k|:=by
          have hleft:|-2*((k:ℝ)+3)*p.coeff (k+1)|=
              2*((k:ℝ)+3)*|p.coeff (k+1)|:=by
            rw [abs_mul,abs_mul,abs_of_nonneg (by positivity:0≤(k:ℝ)+3)]
            norm_num
          have hright:|2*((k:ℝ)+2)*p.coeff k|=
              2*((k:ℝ)+2)*|p.coeff k|:=by rw [abs_mul,abs_of_nonneg hb]
          rw [hleft,hright]
        _≤(2*((k:ℝ)+3))*B+(2*((k:ℝ)+2))*B:=
          add_le_add (mul_le_mul_of_nonneg_left (h _) ha) (mul_le_mul_of_nonneg_left (h _) hb)
        _≤4*((d:ℝ)+3)*B:=by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hB]
    · rw [qStep_coeff_succ,coeff_eq_zero_of_natDegree_lt (show p.natDegree<k+1 by omega),
        coeff_eq_zero_of_natDegree_lt (show p.natDegree<k by omega)]
      simp
      positivity

theorem q_coeffBound (l j:Nat) (hj:j≤l):
    coeffBound (q j) (4*(4*((l:ℝ)+4))^j):=by
  induction j with
  | zero=>
    intro k
    rw [q_zero_coeff]
    split_ifs <;> norm_num
  | succ j ih=>
    have hjl:j≤l:=by omega
    have hdeg:=(q_degree_and_top j).1
    have hbase:0≤4*(4*((l:ℝ)+4))^j:=by positivity
    have hc:((j+1:Nat):ℝ)≤(l:ℝ):=by exact_mod_cast hj
    push_cast at hc
    have hstep:=coeffBound_qStep hdeg.le hbase (ih hjl)
    apply coeffBound_mono hstep
    calc
      _≤4*((l:ℝ)+4)*(4*(4*((l:ℝ)+4))^j):=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hbase
      _=_:=by rw [pow_succ];ring

/-- Multiplication by a linear factor with coefficients at most one
doubles the common coefficient box. This controls the actual W
polynomial without needing a separate normed-polynomial algebra. -/
theorem coeffBound_mul_linear {p:P} {B v:ℝ} (h:coeffBound p B)
    (hB:0≤B) (hv:|v|≤1):coeffBound (p*(X-C v)) (2*B):=by
  intro n
  cases n with
  | zero=>
    rw [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub,abs_neg,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (p.coeff 0)),h 0]
  | succ n=>
    rw [mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    calc
      _≤|p.coeff n| + |p.coeff (n+1)*v|:=by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (p.coeff n) (-(p.coeff (n+1)*v))
      _≤B+B:=by
        rw [abs_mul]
        exact add_le_add (h n) ((mul_le_mul_of_nonneg_left hv
          (abs_nonneg _)).trans (by simpa using h (n+1)))
      _=2*B:=by ring

theorem coeffBound_neg {p:P} {B:ℝ} (hp:coeffBound p B):coeffBound (-p) B:=by
  intro n
  simpa using hp n

/-- Literal coefficient elimination, including its quantitative
loss. The final constant is retained until the mean-zero argument. -/
theorem triangular_elimination (l:Nat) (basis:Nat→P) (Q:ℝ) (hQ:0≤Q)
    (hd:∀ j<l,(basis j).natDegree=j+1)
    (ht:∀ j<l,1≤(basis j).coeff (j+1))
    (hb:∀ j<l,coeffBound (basis j) Q)
    (p:P) (B:ℝ) (hB:0≤B) (hp:p.natDegree≤l) (hc:coeffBound p B):
    ∃ γ:Nat→ℝ,∃ c:ℝ,
      p=C c+∑ j∈range l,C (γ j)*basis j ∧
        ∀ j<l,|γ j|≤B*(1+Q)^l:=by
  induction l generalizing p B with
  | zero=>
    refine ⟨fun _=>0,p.coeff 0,?_,?_⟩
    · simp only [range_zero,sum_empty,add_zero]
      ext n
      cases n with
      | zero=>simp
      | succ n=>rw [coeff_eq_zero_of_natDegree_lt (by omega: p.natDegree<n+1),coeff_C_of_ne_zero (by omega)]
    · intro j hj;omega
  | succ l ih=>
    let g:=p.coeff (l+1)/(basis l).coeff (l+1)
    have htop:1≤(basis l).coeff (l+1):=ht l (by omega)
    have hgt:0<(basis l).coeff (l+1):=lt_of_lt_of_le zero_lt_one htop
    have hg:|g|≤B:=by
      change |p.coeff (l+1)/(basis l).coeff (l+1)|≤B
      rw [abs_div,abs_of_pos hgt]
      apply (div_le_iff₀ hgt).2
      exact (hc (l+1)).trans (by nlinarith [mul_nonneg hB (sub_nonneg.mpr htop)])
    let r:=p-C g*basis l
    have hrdeg:r.natDegree≤l:=by
      apply natDegree_le_of_coeff_zero
      intro n hn
      by_cases he:n=l+1
      · subst n
        change (p-C g*basis l).coeff (l+1)=0
        rw [coeff_sub,coeff_C_mul]
        dsimp [g]
        rw [div_mul_cancel₀ _ hgt.ne',sub_self]
      · change (p-C g*basis l).coeff n=0
        rw [coeff_sub,coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (show p.natDegree<n by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [hd l (by omega)];omega)]
        ring
    have hrbound:coeffBound r (B*(1+Q)):=by
      change coeffBound (p-C g*basis l) (B*(1+Q))
      apply coeffBound_mono (coeffBound_sub hc
        (coeffBound_C_mul (a:=g) (hb l (by omega))))
      calc
        _≤B+B*Q:=add_le_add_right (mul_le_mul_of_nonneg_right hg hQ) B
        _=_:=by ring
    have hBn:0≤B*(1+Q):=by positivity
    obtain ⟨γ,c,he,hγ⟩:=ih
      (fun j hj=>hd j (by omega)) (fun j hj=>ht j (by omega))
      (fun j hj=>hb j (by omega)) r (B*(1+Q)) hBn hrdeg hrbound
    let δ:=Function.update γ l g
    have hδ (j:Nat) (hj:j≠l):δ j=γ j:=Function.update_of_ne hj _ _
    have hδself:δ l=g:=Function.update_self _ _ _
    have hs:(∑ j∈range l,C (δ j)*basis j)=∑ j∈range l,C (γ j)*basis j:=by
      apply sum_congr rfl
      intro j hj
      rw [hδ j (mem_range.1 hj).ne]
    refine ⟨δ,c,?_,?_⟩
    · rw [sum_range_succ,hs,hδself]
      calc
        p=r+C g*basis l:=by dsimp [r];ring
        _=_:=by rw [he];ring
    · intro j hj
      by_cases h:j=l
      · subst j
        rw [hδself]
        exact hg.trans (by
          have hpw:1≤(1+Q)^(l+1):=one_le_pow₀ (by linarith)
          nlinarith [mul_nonneg hB (sub_nonneg.mpr hpw)])
      · rw [hδ j h]
        exact (hγ j (by omega)).trans_eq (by rw [pow_succ];ring)

#print axioms qMiddle_coeff
#print axioms qStep_coeff_zero
#print axioms qStep_coeff_succ
#print axioms qStep_degree_le
#print axioms qStep_top_coeff
#print axioms q_degree_and_top
#print axioms qStep_eval
#print axioms coeffBound_qStep
#print axioms q_coeffBound
#print axioms coeffBound_mul_linear
#print axioms triangular_elimination
#print axioms q_rec_zero
#print axioms q_rec_succ
#print axioms q_rec_unique
end
end WignerPaperIFixedEuler
