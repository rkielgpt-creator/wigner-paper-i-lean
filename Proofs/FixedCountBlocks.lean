module
public import FixedCountCoords
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Coefficients and compatibility in the simultaneous coordinates

The symmetric matrices below are the quadratic forms on the flat
momentum vectors. The linear coefficients are twice the symplectic
pairings with the translated Hamiltonian vector.
-/
noncomputable section
namespace Flandrin.FixedCount.Pencil

open Matrix
open scoped Matrix

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] {P : Pencil ι V}
variable [Fintype ι] {r n : ℕ}

theorem osc_quadratic (U : P.Frame P.Mode P.osc r) (i : ι) :
    ∃ a : Vec r, (∀ k, 0 ≤ a k) ∧ ∀ x : Pair r,
      P.ω (P.F i (U.eval x)) (U.eval x) =
        ∑ k, a k * ((x.1 k)^2 + (x.2 k)^2) := by
  choose a ha hq hp using fun k => U.adapted k i
  refine ⟨a,ha,?_⟩
  intro x
  conv_lhs => arg 1; arg 2; arg 2; rw [U.eval_apply]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hq, hp, U.q_eval, U.p_eval, smul_eq_mul]
  ring

variable (B : P.Frame P.NullPair P.flat n)

def stiffness (i : ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => P.ω (P.F i (B.p k)) (B.p j)

def position (w : V) : Vec n := fun j => 2 * P.ω w (B.q j)
def momentum (w : V) : Vec n := fun j => 2 * P.ω w (B.p j)

theorem stiffness_apply (i : ι) (j k : Fin n) :
    stiffness B i j k = P.ω (P.F i (B.p k)) (B.p j) := rfl

theorem stiffness_symmetric (i : ι) : (stiffness B i).IsSymm := by
  ext j k
  exact P.sym i _ _

theorem eval_momentum (i : ι) (x : Pair n) (j : Fin n) :
    P.ω (P.F i (B.eval x)) (B.p j) = (stiffness B i *ᵥ x.2) j := by
  rw [B.eval_apply, map_sum, map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_add, map_smul, B.adapted k i, smul_zero, zero_add, LinearMap.smul_apply,
    smul_eq_mul, stiffness_apply]
  ring

theorem eval_position (i : ι) (x : Pair n) (j : Fin n) :
    P.ω (P.F i (B.eval x)) (B.q j) = 0 := by
  rw [P.sym, B.adapted j i, map_zero, LinearMap.zero_apply]

theorem flat_quadratic (i : ι) (x : Pair n) :
    P.ω (P.F i (B.eval x)) (B.eval x) = x.2 ⬝ᵥ (stiffness B i *ᵥ x.2) := by
  conv_lhs => arg 2; rw [B.eval_apply]
  rw [map_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_add, map_smul, map_smul, eval_position B i, eval_momentum B i,
    smul_zero, zero_add, smul_eq_mul]

theorem stiffness_psd (i : ι) : (stiffness B i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · exact Matrix.IsHermitian.ext fun j k => by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k)
        (stiffness_symmetric B i).eq
  · intro x
    have h := P.pos i (B.eval (0,x))
    rw [flat_quadratic] at h
    simpa using h

theorem flat_linear (w : V) (x : Pair n) :
    2 * P.ω w (B.eval x) = momentum B w ⬝ᵥ x.2 + position B w ⬝ᵥ x.1 := by
  rw [B.eval_apply, map_sum, Finset.mul_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentum,position,map_add,map_smul,smul_eq_mul]
  ring

theorem position_eval (x : Pair n) : position B (B.eval x) = (-2:ℝ) • x.2 := by
  funext k
  simp only [position, Pi.smul_apply, smul_eq_mul, P.skew (B.eval x) (B.q k), B.q_eval]
  ring

theorem momentum_eval (x : Pair n) : momentum B (B.eval x) = (2:ℝ) • x.1 := by
  funext k
  simp only [momentum, Pi.smul_apply, smul_eq_mul, P.skew (B.eval x) (B.p k), B.p_eval,neg_neg]

theorem compatibility_linear {w z : V} (hw : w ∈ P.flat) (hz : z ∈ P.flat)
    (h : P.ω w z = 0) : position B w ⬝ᵥ momentum B z = position B z ⬝ᵥ momentum B w := by
  obtain ⟨x,rfl⟩ := B.eval_exists hw
  obtain ⟨y,rfl⟩ := B.eval_exists hz
  rw [B.eval_pair, pairing, sub_eq_zero, dotProduct_comm x.1] at h
  simp only [position_eval, momentum_eval, smul_dotProduct, dotProduct_smul, smul_eq_mul, h]

theorem compatibility_quadratic {w z : V} (hw : w ∈ P.flat) (hz : z ∈ P.flat)
    (i j : ι) (h : P.F j w = P.F i z) :
    stiffness B j *ᵥ position B w = stiffness B i *ᵥ position B z := by
  obtain ⟨x,rfl⟩ := B.eval_exists hw
  obtain ⟨y,rfl⟩ := B.eval_exists hz
  rw [position_eval,position_eval, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  funext k
  rw [← eval_momentum B j x k, ← eval_momentum B i y k, h]

#print axioms osc_quadratic
#print axioms stiffness_psd
#print axioms compatibility_linear
#print axioms compatibility_quadratic
end Flandrin.FixedCount.Pencil
