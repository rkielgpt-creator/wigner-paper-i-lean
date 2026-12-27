module
public import CarrierPivot

@[expose] public section

/-! # Coefficients for one step of negative Gram-Schmidt

The rows of the new matrix express the normalized projected vector
and the old family in terms of the enlarged list of test vectors.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}

def pivotRows (a : Fin n → Fin n → ℂ) (b : Fin n → ℂ) (d : ℂ) :
    Fin (n+1) → Fin (n+1) → ℂ :=
  Fin.cons (Fin.cons d (fun l => d * ∑ j, b j * a j l))
    (fun i => Fin.cons 0 (a i))

theorem pivotRows_apply (a : Fin n → Fin n → ℂ) (b : Fin n → ℂ) (d : ℂ)
    (y : E) (e : Fin n → E) :
    (fun i => ∑ l, pivotRows a b d i l • Fin.cons y e l) =
      Fin.cons (d • (y + ∑ j, b j • ∑ l, a j l • e l))
        (fun i => ∑ l, a i l • e l) := by
  funext i
  cases i using Fin.cases
  · simp only [Fin.sum_univ_succ,pivotRows,Fin.cons_zero,Fin.cons_succ,
      smul_add,Finset.smul_sum,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
  · simp [Fin.sum_univ_succ,pivotRows]

variable {X : Type*} [TopologicalSpace X] {x : X}

theorem pivotRows_continuousAt {a : X → Fin n → Fin n → ℂ} {b : X → Fin n → ℂ}
    {d : X → ℂ} (ha : ∀ i j, ContinuousAt (fun y => a y i j) x)
    (hb : ∀ j, ContinuousAt (fun y => b y j) x) (hd : ContinuousAt d x) :
    ∀ i j, ContinuousAt (fun y => pivotRows (a y) (b y) (d y) i j) x := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [pivotRows,Fin.cons_zero,Fin.cons_succ]
  · exact hd
  · rename_i l
    apply hd.mul
    exact tendsto_finsetSum _ fun j _ => (hb j).mul (ha j l)
  · exact continuousAt_const
  · exact ha _ _

#print axioms pivotRows_apply
#print axioms pivotRows_continuousAt
end Wigner.NegativeCorrection
