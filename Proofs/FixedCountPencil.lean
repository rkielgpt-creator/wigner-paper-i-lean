module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic

@[expose] public section

/-!
# The common Hamiltonian splitting for commuting convex quadratics

Supplement, Lemma 1.2. Write the polynomial as
Ω(Fᵢ x,x) + 2 Ω(uᵢ,x) + cᵢ. Thus the Poisson bracket, divided by
four, is Ω(Fᵢ x+uᵢ,Fⱼ x+uⱼ). The proof below works with a general
symplectic form. In particular, no nondegeneracy of a quadratic
part or of their sum is assumed.

Positivity gives a shorter argument for the splitting than a general
stabilization lemma. The kernels already stabilize at the second power.
-/

noncomputable section
namespace Flandrin.FixedCount
open LinearMap Submodule

/-- A finite family of nonnegative Hessians with commuting affine Hamiltonians.
The last clause is the full affine bracket, before collecting its coefficients. -/
structure Pencil (ι V : Type*) [AddCommGroup V] [Module ℝ V] where
  ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  skew : ∀ x y, ω x y = -ω y x
  sep : ∀ x, (∀ y, ω x y = 0) → x = 0
  F : ι → V →ₗ[ℝ] V
  u : ι → V
  sym : ∀ i x y, ω (F i x) y = ω (F i y) x
  pos : ∀ i x, 0 ≤ ω (F i x) x
  zero : ∀ i x, ω (F i x) x = 0 → F i x = 0
  br : ∀ i j x, ω (F i x + u i) (F j x + u j) = 0

namespace Pencil
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (P : Pencil ι V)

theorem move (i : ι) (x y : V) : P.ω (P.F i x) y = -P.ω x (P.F i y) :=
  (P.sym i x y).trans (P.skew _ _)

theorem const_bracket (i j : ι) : P.ω (P.u i) (P.u j) = 0 := by
  simpa only [map_zero, zero_add] using P.br i j 0

/-- Evaluation at zero and at opposite points separates the two other degrees. -/
theorem separate (i j : ι) (x : V) :
    P.ω (P.F i x) (P.F j x) = 0 ∧
    P.ω (P.F i x) (P.u j) + P.ω (P.u i) (P.F j x) = 0 := by
  have hp := P.br i j x
  have hn := P.br i j (-x)
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    P.const_bracket] at hp hn
  constructor <;> linarith only [hp, hn]

theorem affine_commute (i j : ι) : P.F i (P.u j) = P.F j (P.u i) := by
  apply sub_eq_zero.mp
  apply P.sep
  intro y
  rw [map_sub, LinearMap.sub_apply, P.sym i, P.sym j, P.skew (P.F j y)]
  linarith only [(P.separate i j y).2]

theorem commute (i j : ι) (x : V) :
    P.F i (P.F j x) = P.F j (P.F i x) := by
  apply sub_eq_zero.mp
  apply P.sep
  intro y
  have h := (P.separate i j (x+y)).1
  simp only [map_add, LinearMap.add_apply, (P.separate i j x).1,
    (P.separate i j y).1] at h
  rw [map_sub, LinearMap.sub_apply, P.sym i, P.sym j, P.skew (P.F j y)]
  linarith only [h]

variable [Fintype ι]

/-- Hamiltonian of the sum of the quadratic parts. -/
def total : V →ₗ[ℝ] V := ∑ i, P.F i

theorem total_apply (x : V) : P.total x = ∑ i, P.F i x :=
  LinearMap.sum_apply _ _ _

theorem total_commute (i : ι) (x : V) : P.total (P.F i x) = P.F i (P.total x) := by
  rw [P.total_apply, P.total_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => P.commute j i x

theorem total_sym (x y : V) : P.ω (P.total x) y = P.ω (P.total y) x := by
  rw [P.total_apply, P.total_apply, map_sum, map_sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => P.sym i x y

theorem total_move (x y : V) : P.ω (P.total x) y = -P.ω x (P.total y) :=
  (P.total_sym x y).trans (P.skew _ _)

theorem total_pos (x : V) : 0 ≤ P.ω (P.total x) x := by
  rw [P.total_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_nonneg fun i _ => P.pos i x

theorem common_zero {x : V} (h : P.ω (P.total x) x = 0) (i : ι) :
    P.F i x = 0 := by
  rw [P.total_apply, map_sum, LinearMap.sum_apply] at h
  exact P.zero i x ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => P.pos j x)).mp h i
    (Finset.mem_univ i))

theorem null_iff {x : V} : P.total x = 0 ↔ ∀ i, P.F i x = 0 := by
  constructor
  · intro h
    exact P.common_zero (by rw [h, map_zero, LinearMap.zero_apply])
  · intro h
    rw [P.total_apply]
    exact Finset.sum_eq_zero (fun i _ => h i)

theorem total_zero {x : V} (h : P.ω (P.total x) x = 0) : P.total x = 0 :=
  P.null_iff.mpr (P.common_zero h)

/-- The square already has the stable kernel, without computing eigenvalues. -/
theorem stabilize {x : V} (h : P.total (P.total (P.total x)) = 0) :
    P.total (P.total x) = 0 := by
  apply P.total_zero
  have e := P.total_move (P.total (P.total x)) x
  rw [h, map_zero, LinearMap.zero_apply] at e
  linarith only [e]

def osc : Submodule ℝ V := LinearMap.range (P.total.comp P.total)

def flat : Submodule ℝ V := LinearMap.ker (P.total.comp P.total)

theorem mem_osc {x : V} : x ∈ P.osc ↔ ∃ y, P.total (P.total y) = x := Iff.rfl

theorem mem_flat {x : V} : x ∈ P.flat ↔ P.total (P.total x) = 0 := Iff.rfl

theorem osc_inter_flat {x : V} (hx : x ∈ P.osc) (hy : x ∈ P.flat) : x = 0 := by
  obtain ⟨y, rfl⟩ := P.mem_osc.mp hx
  exact P.stabilize (P.stabilize (P.mem_flat.mp hy))

theorem splitting [FiniteDimensional ℝ V] : IsCompl P.osc P.flat := by
  apply (Submodule.isCompl_iff_disjoint _ _
    (LinearMap.finrank_range_add_finrank_ker (P.total.comp P.total)).ge).mpr
  exact Submodule.disjoint_def.mpr fun _ => P.osc_inter_flat

theorem osc_orthogonal_flat {x y : V} (hx : x ∈ P.osc) (hy : y ∈ P.flat) :
    P.ω x y = 0 := by
  obtain ⟨z,rfl⟩ := P.mem_osc.mp hx
  rw [P.total_move, P.total_move, P.mem_flat.mp hy, map_zero, neg_zero, neg_zero]

theorem osc_invariant (i : ι) {x : V} (hx : x ∈ P.osc) : P.F i x ∈ P.osc := by
  obtain ⟨z,rfl⟩ := P.mem_osc.mp hx
  exact P.mem_osc.mpr ⟨P.F i z, by rw [P.total_commute, P.total_commute]⟩

theorem flat_invariant (i : ι) {x : V} (hx : x ∈ P.flat) : P.F i x ∈ P.flat := by
  exact P.mem_flat.mpr (by rw [P.total_commute, P.total_commute, P.mem_flat.mp hx, map_zero])

theorem no_mixed_terms (i : ι) {x y : V} (hx : x ∈ P.osc) (hy : y ∈ P.flat) :
    P.ω (P.F i x) y = 0 := P.osc_orthogonal_flat (P.osc_invariant i hx) hy

theorem definite_osc {x : V} (hx : x ∈ P.osc) (hne : x ≠ 0) :
    0 < P.ω (P.total x) x := by
  refine lt_of_le_of_ne (P.total_pos x) fun h => hne (P.osc_inter_flat hx ?_)
  exact P.mem_flat.mpr (by rw [P.total_zero h.symm, map_zero])

/-- In the flat sector even mixed products of two Hamiltonians vanish. -/
theorem flat_product (i j : ι) {x : V} (hx : x ∈ P.flat) : P.F i (P.F j x) = 0 := by
  have h : P.total (P.F j x) = 0 := by
    rw [P.total_commute]
    exact P.null_iff.mp (P.mem_flat.mp hx) j
  exact P.null_iff.mp h i

theorem flat_isotropic (i j : ι) {x y : V} (hy : y ∈ P.flat) :
    P.ω (P.F i x) (P.F j y) = 0 := by
  rw [P.move, P.flat_product i j hy, map_zero, neg_zero]

variable [FiniteDimensional ℝ V]

theorem decompose (x : V) :
    ∃ y ∈ P.osc, ∃ z ∈ P.flat, y + z = x := by
  apply Submodule.mem_sup.mp
  rw [P.splitting.sup_eq_top]
  exact Submodule.mem_top

theorem osc_nondegenerate {x : V} (hx : x ∈ P.osc)
    (h : ∀ y ∈ P.osc, P.ω x y = 0) : x = 0 := by
  apply P.sep
  intro y
  obtain ⟨a,ha,b,hb,rfl⟩ := P.decompose y
  rw [map_add, h a ha, P.osc_orthogonal_flat hx hb, zero_add]

theorem flat_nondegenerate {x : V} (hx : x ∈ P.flat)
    (h : ∀ y ∈ P.flat, P.ω x y = 0) : x = 0 := by
  apply P.sep
  intro y
  obtain ⟨a,ha,b,hb,rfl⟩ := P.decompose y
  rw [map_add, h b hb, P.skew x a, P.osc_orthogonal_flat ha hx, neg_zero, zero_add]

/-- On the flat summand, annihilating the total image is equivalent to
annihilation by every Hamiltonian. -/
theorem image_annihilator {x : V} (hx : x ∈ P.flat) :
    (∀ y ∈ P.flat, P.ω x (P.total y) = 0) ↔ ∀ i, P.F i x = 0 := by
  rw [← P.null_iff]
  constructor
  · intro h
    refine P.flat_nondegenerate (x := P.total x) ?_ ?_
    · exact P.mem_flat.mpr (by rw [P.mem_flat.mp hx, map_zero])
    · intro y hy
      rw [P.total_move, h y hy, neg_zero]
  · intro h y _
    rw [← neg_eq_zero, ← P.total_move, h, map_zero, LinearMap.zero_apply]

theorem osc_preimage {x : V} (hx : x ∈ P.osc) :
    ∃ y ∈ P.osc, P.total y = x := by
  obtain ⟨z,rfl⟩ := P.mem_osc.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := P.decompose z
  refine ⟨P.total a, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := P.mem_osc.mp ha
    exact P.mem_osc.mpr ⟨P.total t, rfl⟩
  · rw [map_add, map_add, P.mem_flat.mp hb, add_zero]

/-- Translation vector belonging to the oscillatory block, common to the
whole family. Each translated Hamiltonian vector lies in the flat block. -/
theorem common_translation :
    ∃ t ∈ P.osc, ∀ i, P.F i t + P.u i ∈ P.flat := by
  obtain ⟨a,ha,b,hb,h⟩ := P.decompose (∑ j, P.u j)
  obtain ⟨s,hs,hs'⟩ := P.osc_preimage ha
  refine ⟨-s,P.osc.neg_mem hs,fun i => ?_⟩
  have he : P.total (P.u i) = P.F i (∑ j, P.u j) := by
    rw [P.total_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => P.affine_commute j i
  have ht : P.total (P.F i (-s) + P.u i) = P.F i b := by
    rw [map_add, P.total_commute, map_neg, hs', map_neg, he, ← h, map_add,
      neg_add_cancel_left]
  apply P.mem_flat.mpr
  rw [ht, P.total_commute]
  exact P.null_iff.mp (P.mem_flat.mp hb) i

def polynomial (i : ι) (c : ℝ) (x : V) : ℝ :=
  P.ω (P.F i x) x + 2 * P.ω (P.u i) x + c

/-- Simultaneous affine splitting at the level of the original polynomials.
The first part has no linear term. The second depends only on flat coordinates. -/
theorem split_polynomials :
    ∃ t ∈ P.osc, ∀ i, P.F i t + P.u i ∈ P.flat ∧
      ∀ (c : ℝ) (x y : V), x ∈ P.osc → y ∈ P.flat →
        P.polynomial i c (t+x+y) = P.ω (P.F i x) x +
          (P.ω (P.F i y) y + 2 * P.ω (P.F i t + P.u i) y + P.polynomial i c t) := by
  obtain ⟨t, ht, ht'⟩ := P.common_translation
  refine ⟨t, ht, fun i => ⟨ht' i, ?_⟩⟩
  intro c x y hx hy
  have e : P.ω (P.F i t + P.u i) x = 0 := by
    rw [P.skew, P.osc_orthogonal_flat hx (ht' i), neg_zero]
  simp only [polynomial, map_add, LinearMap.add_apply] at e ⊢
  linarith only [e,P.sym i x t,P.sym i y t,P.sym i x y,P.no_mixed_terms i hx hy]

#print axioms splitting
#print axioms flat_product
#print axioms image_annihilator
#print axioms split_polynomials

end Pencil
end Flandrin.FixedCount
