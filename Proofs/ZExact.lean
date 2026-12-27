module
public import Rec
public import ProductRec

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
/-- The full signed expectation of labeled independent exponential clocks equals
the explicit Cauchy product. Includes empty and singleton dimensions and every
order of the distinct rates; this is not a recurrence assumed of the integral. -/
theorem Zclock_eq_product {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a) :
    Zclock a = Zprod (List.ofFn a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      letI := expVector_prob a ha
      simp [Zclock,List.ofFn_zero,orientation_nil,Zprod_nil]
    | succ n =>
      cases n with
      | zero =>
        letI := expVector_prob a ha
        simp [Zclock,List.ofFn_succ,List.ofFn_zero,orientation_cons,orientation_nil,parity,Zprod_cons,Zprod_nil,gapRow]
      | succ n =>
        let b : Fin (n+1) → ℝ := a ∘ Fin.succ
        have hb : ∀ i,0 < b i := fun i => ha _
        have hbd : Function.Injective b := hd.comp (Fin.succ_injective _)
        have hhead : Fin.cons (a 0) b = a := Fin.cons_self_tail a
        rw [←hhead, Zclock_rec b hb (a 0) (ha 0)]
        have hlist : List.ofFn (Fin.cons (a 0) b) = a 0 :: List.ofFn b := by simp [List.ofFn_succ]
        rw [hlist,tuple_product_rec b hb hbd (a 0) (ha 0)]
        rw [ih (n+1) (by omega) b hb hbd]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        rw [ih n (by omega) (b ∘ i.succAbove) (fun j => hb _) (hbd.comp Fin.succAbove_right_injective)]
#print axioms Zclock_eq_product
end
end Flandrin
