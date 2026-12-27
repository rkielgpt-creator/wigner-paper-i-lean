module
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset
noncomputable section
theorem shell_card_upper (d k:ℕ) :
 (Finset.piAntidiag (univ:Finset (Fin (d+1))) k).card ≤ (k+1)^d := by
  classical
  let S:=Finset.piAntidiag (univ:Finset (Fin (d+1))) k
  have hs (a:S) : ∑i,a.val i=k := (Finset.mem_piAntidiag.mp a.property).1
  have hc (a:S) (i:Fin (d+1)) : a.val i≤k := by
    rw [←hs a]
    exact Finset.single_le_sum (fun j _=>Nat.zero_le (a.val j)) (mem_univ i)
  let T (a:S) (i:Fin d) : Fin (k+1):=⟨a.val i.castSucc,Nat.lt_succ_of_le (hc a _)⟩
  have ht : Function.Injective T := by
    intro a b he
    have h (i:Fin d) : a.val i.castSucc=b.val i.castSucc := congrArg Fin.val (congrFun he i)
    have ha:=hs a
    have hb:=hs b
    rw [Fin.sum_univ_castSucc] at ha hb
    have hab:(∑i:Fin d,a.val i.castSucc)=∑i:Fin d,b.val i.castSucc := Finset.sum_congr rfl (fun i _=>h i)
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ h i
    omega
  have H:=Fintype.card_le_of_injective T ht
  simpa [S] using H
theorem shell_card_pos (d k:ℕ) : 0<(Finset.piAntidiag (univ:Finset (Fin (d+1))) k).card := by
  rw [Finset.card_pos]
  refine ⟨fun i=>if i=0 then k else 0,?_⟩
  simp [Finset.mem_piAntidiag]
#print axioms shell_card_upper
end
end Flandrin