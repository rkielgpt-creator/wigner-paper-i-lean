module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real Finset
noncomputable section
/-- A finite family of exponential tests can be balanced simultaneously by real
    signs. Constructive conditional-expectation proof of the Rademacher mgf
    estimate; no probability-space or flat-polynomial assertion is assumed. -/
theorem balance_exponential {ι J:Type*} [DecidableEq ι] [Fintype J]
  (s:Finset ι) (a:J→ι→ℝ) (w:J→ℝ) (hw:∀j,0≤w j) :
 ∃ϵ:ι→ℝ,(∀i,ϵ i=1 ∨ ϵ i= -1) ∧
   ∑j,w j*Real.exp (∑i∈s,ϵ i*a j i)≤ ∑j,w j*Real.exp (∑i∈s,(a j i)^2/2) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _=>1,fun _=>Or.inl rfl,by simp⟩
  | @insert i s hi ih =>
    let v (j:J):=Real.exp (∑k∈s,(a j k)^2/2)
    let P:=∑j,(w j*Real.exp (a j i))*v j
    let N:=∑j,(w j*Real.exp (-(a j i)))*v j
    let B:=∑j,w j*Real.exp ((a j i)^2/2)*v j
    have av:P+N≤2*B := by
      dsimp only [P,N,B]
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_le_sum;intro j _
      have h:=Real.cosh_le_exp_half_sq (a j i)
      rw [Real.cosh_eq] at h
      have hn:0≤w j*v j:=mul_nonneg (hw j) (Real.exp_pos _).le
      nlinarith only [mul_le_mul_of_nonneg_right (show Real.exp (a j i)+Real.exp (-(a j i))≤2*Real.exp ((a j i)^2/2) by linarith) hn]
    obtain ⟨u,hu,hub⟩ : ∃u:ℝ,(u=1 ∨ u= -1) ∧ (∑j,(w j*Real.exp (u*a j i))*v j)≤B := by
      by_cases h:P≤B
      · exact ⟨1,Or.inl rfl,by simpa [P] using h⟩
      · exact ⟨-1,Or.inr rfl,by simpa [N] using (show N≤B by linarith)⟩
    obtain ⟨z,hz,hzz⟩:=ih (fun j=>w j*Real.exp (u*a j i)) (fun j=>mul_nonneg (hw j) (Real.exp_pos _).le)
    let y:ι→ℝ:=Function.update z i u
    have hy (k:ι) (hk:k∈s):y k=z k := Function.update_of_ne (by intro he;subst k;exact hi hk) _ _
    use y
    constructor
    · intro k;by_cases hh:k=i
      · subst k;simpa [y] using hu
      · simpa [y,Function.update_of_ne hh] using hz k
    · simp_rw [Finset.sum_insert hi,Real.exp_add]
      have H (j:J): (∑k∈s,y k*a j k)=(∑k∈s,z k*a j k) :=
        Finset.sum_congr rfl (fun k hk=>by rw [hy k hk])
      simp_rw [H]
      simp only [y,Function.update_self,←mul_assoc]
      exact hzz.trans hub
/-- A simultaneous finite net bound; using exponential parameter one gives
    a log-cardinality loss, sufficient for fixed-dimension divergence. -/
theorem finite_grid_signs {ι J:Type*} [DecidableEq ι] [Fintype J] [Nonempty J]
 (s:Finset ι) (a:J→ι→ℝ) (ha:∀j,∑i∈s,(a j i)^2≤1) :
 ∃ϵ:ι→ℝ,(∀i,ϵ i=1 ∨ ϵ i= -1) ∧ ∀j,∑i∈s,ϵ i*a j i≤Real.log (Fintype.card J)+1/2 := by
  classical
  obtain ⟨z,hz,h⟩:=balance_exponential s a (fun _=>1) (fun _=>zero_le_one)
  refine ⟨z,hz,?_⟩
  simp only [one_mul] at h
  intro j
  have a1:Real.exp (∑i∈s,z i*a j i)≤∑l,Real.exp (∑i∈s,z i*a l i) :=
    Finset.single_le_sum (f := fun l => Real.exp (∑i∈s,z i*a l i)) (fun l _=>(Real.exp_pos _).le) (Finset.mem_univ j)
  have h1 (l:J): (∑i∈s,(a l i)^2/2)≤1/2 := by
    rw [←Finset.sum_div]
    linarith [ha l]
  have h2: (∑l,Real.exp (∑i∈s,(a l i)^2/2)) ≤ (Fintype.card J:ℝ)*Real.exp (1/2) := by
    calc _ ≤ ∑_l:J,Real.exp (1/2) := Finset.sum_le_sum (fun l _=>Real.exp_le_exp.mpr (h1 l))
         _ = _ := by simp
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log (by exact_mod_cast Fintype.card_pos (α:=J))]
  exact (a1.trans h).trans h2
#print axioms balance_exponential
#print axioms finite_grid_signs
end
end Flandrin