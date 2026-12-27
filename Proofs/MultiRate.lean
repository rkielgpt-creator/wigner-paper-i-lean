module
public import AllClock
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Flandrin
open scoped BigOperators
noncomputable section
abbrev poleSlots {d:ℕ} (k:Fin d→ℕ) := Σ i:Fin d,Fin (k i)
def poleRate {d:ℕ} (k:Fin d→ℕ) (a:Fin d→ℝ) (j:Fin (Fintype.card (poleSlots k))) : ℝ :=
  a ((Fintype.equivFin (poleSlots k)).symm j).1
theorem poleRate_prod {d:ℕ} (k:Fin d→ℕ) (a:Fin d→ℝ) (f:ℝ→ℝ) :
    (∏ j:Fin (Fintype.card (poleSlots k)),f (poleRate k a j))=∏ i,(f (a i))^(k i) := by
  rw [show (∏ j:Fin (Fintype.card (poleSlots k)),f (poleRate k a j)) =
     ∏ j:poleSlots k, f (a j.1) from
    (Fintype.equivFin (poleSlots k)).symm.prod_comp (fun j => f (a j.1))]
  rw [Fintype.prod_sigma]; simp
theorem poleSlot_pos {d:ℕ} (k:Fin d→ℕ) (hk:∃i,0<k i) : 0<Fintype.card (poleSlots k) := by
  obtain ⟨i,hi⟩ := hk
  exact Fintype.card_pos_iff.mpr ⟨⟨i,⟨0,hi⟩⟩⟩
#print axioms poleRate_prod
end
end Flandrin
