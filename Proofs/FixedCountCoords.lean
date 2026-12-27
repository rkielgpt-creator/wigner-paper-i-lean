module
public import FixedCountAdapt

@[expose] public section

/-! # Symplecticity and invertibility of the simultaneous coordinate change -/
noncomputable section
namespace Flandrin.FixedCount
open LinearMap Submodule

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Pair (n : ℕ) := Vec n × Vec n

def pairing {n : ℕ} (x y : Pair n) : ℝ := x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1

namespace Pencil
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {P : Pencil ι V}
variable {S : Submodule ℝ V} {R : V → V → Prop} {n r : ℕ}

namespace Frame

variable (B : P.Frame R S n)

def eval : Pair n →ₗ[ℝ] V where
  toFun x := ∑ i, (x.1 i • B.q i + x.2 i • B.p i)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_add_add_comm _ _ _ _
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_add, smul_smul]

theorem eval_apply (x : Pair n) :
    B.eval x = ∑ i, (x.1 i • B.q i + x.2 i • B.p i) := rfl

theorem eval_mem (x : Pair n) : B.eval x ∈ S := by
  rw [B.eval_apply]
  exact S.sum_mem fun i _ => S.add_mem (S.smul_mem _ (B.qmem i)) (S.smul_mem _ (B.pmem i))

theorem eval_exists {x : V} (hx : x ∈ S) : ∃ a, B.eval a = x := by
  obtain ⟨a,b,h⟩ := B.full x hx
  exact ⟨(a,b),h⟩

theorem pq (i j : Fin n) : P.ω (B.p i) (B.q j) = -(if i = j then 1 else 0) := by
  rw [P.skew, B.qp]
  simp [eq_comm]

theorem q_eval (x : Pair n) (i : Fin n) : P.ω (B.q i) (B.eval x) = x.2 i := by
  rw [B.eval_apply, map_sum]
  simp [map_add, map_smul, B.qq, B.qp]

theorem p_eval (x : Pair n) (i : Fin n) : P.ω (B.p i) (B.eval x) = -x.1 i := by
  rw [B.eval_apply, map_sum]
  simp [map_add, map_smul, B.pp, B.pq]

theorem eval_injective : Function.Injective B.eval := by
  intro x y h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact neg_injective ((B.p_eval x i).symm.trans ((congrArg (P.ω (B.p i)) h).trans
      (B.p_eval y i)))
  · rw [← B.q_eval, ← B.q_eval y, h]

theorem eval_pair (x y : Pair n) : P.ω (B.eval x) (B.eval y) = pairing x y := by
  rw [B.eval_apply x]
  rw [map_sum,LinearMap.sum_apply,pairing,dotProduct,dotProduct,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    B.q_eval,B.p_eval]
  ring

end Frame

variable [Fintype ι]
variable (U : P.Frame P.Mode P.osc r) (B : P.Frame P.NullPair P.flat n)

def combined : Pair r × Pair n →ₗ[ℝ] V := U.eval.coprod B.eval

theorem combined_apply (x : Pair r × Pair n) :
    combined U B x = U.eval x.1 + B.eval x.2 := rfl

theorem combined_pair (x y : Pair r × Pair n) :
    P.ω (combined U B x) (combined U B y) = pairing x.1 y.1 + pairing x.2 y.2 := by
  have hxy := P.osc_orthogonal_flat (U.eval_mem x.1) (B.eval_mem y.2)
  have hyx := P.osc_orthogonal_flat (U.eval_mem y.1) (B.eval_mem x.2)
  simp only [combined_apply, map_add, LinearMap.add_apply, U.eval_pair, B.eval_pair,
    P.skew (B.eval x.2) (U.eval y.1), hxy, hyx, neg_zero, zero_add, add_zero]

theorem combined_injective : Function.Injective (combined U B) := by
  intro x y h
  rw [combined_apply, combined_apply] at h
  have e : U.eval x.1 - U.eval y.1 = B.eval y.2 - B.eval x.2 := by
    exact sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm _ _))
  have h0 : U.eval x.1 - U.eval y.1 = 0 := by
    apply P.osc_inter_flat (P.osc.sub_mem (U.eval_mem x.1) (U.eval_mem y.1))
    rw [e]
    exact P.flat.sub_mem (B.eval_mem _) (B.eval_mem _)
  refine Prod.ext (U.eval_injective (sub_eq_zero.mp h0)) ?_
  exact B.eval_injective (sub_eq_zero.mp (e.symm.trans h0)).symm

variable [FiniteDimensional ℝ V]

theorem combined_surjective : Function.Surjective (combined U B) := by
  intro x
  obtain ⟨a,ha,b,hb,h⟩ := P.decompose x
  obtain ⟨u,rfl⟩ := U.eval_exists ha
  obtain ⟨v,rfl⟩ := B.eval_exists hb
  exact ⟨(u,v),h⟩

def change : (Pair r × Pair n) ≃ₗ[ℝ] V := LinearEquiv.ofBijective (combined U B)
  ⟨combined_injective U B,combined_surjective U B⟩

theorem change_eq (x : Pair r × Pair n) :
    change U B x = U.eval x.1 + B.eval x.2 := rfl

#print axioms combined_pair
#print axioms change
end Pencil
end Flandrin.FixedCount
