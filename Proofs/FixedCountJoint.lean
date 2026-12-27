module
public import FixedCountPencil
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# A simultaneous oscillator plane

On any nonzero common invariant subspace of the oscillatory part, the
sum of the quadratic forms is an inner product. The operators F Fᵢ are
symmetric in this metric and commute with every Fⱼ. Restricting to one
eigenspace at a time produces a common direction, without imposing any
simplicity or distinctness assumption on the frequencies.
-/

noncomputable section
namespace Flandrin.FixedCount.Pencil
open Module LinearMap Submodule
open scoped RealInnerProductSpace

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (P : Pencil ι V)
variable [Fintype ι]

def Stable (S : Submodule ℝ V) : Prop :=
  ∀ i, ∀ x ∈ S, P.F i x ∈ S

theorem stable_total {S : Submodule ℝ V} (hs : P.Stable S) {x : V} (hx : x ∈ S) :
    P.total x ∈ S := by
  rw [P.total_apply]
  exact S.sum_mem (fun i _ => hs i x hx)

@[instance_reducible] def energyCore {S : Submodule ℝ V} (hS : S ≤ P.osc) : InnerProductSpace.Core ℝ S where
  inner x y := P.ω (P.total x) y
  conj_inner_symm x y := by simpa using P.total_sym y x
  re_inner_nonneg x := P.total_pos x
  add_left x y z := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  smul_left x y r := by simp
  definite x hx := by
    apply Submodule.coe_eq_zero.mp
    by_contra h
    exact (P.definite_osc (hS x.property) h).ne' hx

theorem symmetric_product (i : ι) (x y : V) :
    P.ω (P.total (P.total (P.F i x))) y =
      P.ω (P.total x) (P.total (P.F i y)) := by
  rw [P.total_commute, P.total_move, P.move, neg_neg, P.total_commute]

variable [FiniteDimensional ℝ V]

set_option maxHeartbeats 900000 in
theorem one_eigen {S : Submodule ℝ V} (hS : S ≤ P.osc) (hs : P.Stable S)
    (hne : S ≠ ⊥) (i : ι) :
    ∃ μ : ℝ, ∃ x ∈ S, x ≠ 0 ∧ P.total (P.F i x) = μ • x := by
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  let C : InnerProductSpace.Core ℝ S := P.energyCore hS
  let : NormedAddCommGroup S := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ S := InnerProductSpace.ofCore C.toCore
  let T : S →ₗ[ℝ] S := (P.total.comp (P.F i)).restrict
    (fun x hx => P.stable_total hs (hs i x hx))
  have hT : T.IsSymmetric := fun x y => P.symmetric_product i x y
  let n := finrank ℝ S
  let k : Fin n := ⟨0, finrank_pos⟩
  let b := hT.eigenvectorBasis (n := n) rfl
  refine ⟨hT.eigenvalues (n := n) rfl k, b k, (b k).property, ?_, ?_⟩
  · exact fun he => b.orthonormal.ne_zero k (Submodule.coe_eq_zero.mp he)
  · exact congrArg Subtype.val (hT.apply_eigenvectorBasis (n := n) rfl k)

theorem joint_space {S : Submodule ℝ V} (hS : S ≤ P.osc) (hs : P.Stable S)
    (hne : S ≠ ⊥) (s : Finset ι) :
    ∃ T : Submodule ℝ V, T ≤ S ∧ T ≠ ⊥ ∧ P.Stable T ∧
      ∀ i ∈ s, ∃ μ : ℝ, ∀ x ∈ T, P.total (P.F i x) = μ • x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,le_rfl,hne,hs,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,ht,htn,hts,htμ⟩ := ih
    obtain ⟨μ,x,hx,hxn,hμ⟩ := P.one_eigen (ht.trans hS) hts htn i
    let U := T ⊓ Module.End.eigenspace (P.total.comp (P.F i)) μ
    have mem (y : V) : y ∈ U ↔ y ∈ T ∧ P.total (P.F i y) = μ • y := by
      simp only [U, Submodule.mem_inf, Module.End.mem_eigenspace_iff, LinearMap.comp_apply]
    refine ⟨U, le_trans inf_le_left ht, U.ne_bot_iff.mpr ⟨x,(mem x).mpr ⟨hx,hμ⟩,hxn⟩,?_,?_⟩
    · intro j y hy
      obtain ⟨hyT,hyμ⟩ := (mem y).mp hy
      refine (mem _).mpr ⟨hts j y hyT,?_⟩
      rw [P.commute i j, P.total_commute, hyμ, map_smul]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ⟨μ,fun y hy => ((mem y).mp hy).2⟩
      obtain ⟨r,hr⟩ := htμ j hj'
      exact ⟨r,fun y hy => hr y ((mem y).mp hy).1⟩

theorem joint_vector {S : Submodule ℝ V} (hS : S ≤ P.osc) (hs : P.Stable S)
    (hne : S ≠ ⊥) :
    ∃ x ∈ S, x ≠ 0 ∧ ∃ μ : ι → ℝ, (∀ i, P.total (P.F i x) = μ i • x) ∧
      P.total (P.total x) = (∑ i, μ i) • x := by
  obtain ⟨T,ht,htn,_,htμ⟩ := P.joint_space hS hs hne Finset.univ
  obtain ⟨x,hx,hxn⟩ := T.ne_bot_iff.mp htn
  choose μ hμ using fun i => htμ i (Finset.mem_univ i)
  refine ⟨x,ht hx,hxn,μ,fun i => hμ i x hx,?_⟩
  rw [P.total_apply x, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => hμ i x hx

omit [FiniteDimensional ℝ V] in
theorem osc_total_inj {x y : V} (hx : x ∈ P.osc) (hy : y ∈ P.osc)
    (he : P.total x = P.total y) : x = y := by
  apply sub_eq_zero.mp
  apply P.osc_inter_flat (P.osc.sub_mem hx hy)
  rw [P.mem_flat, map_sub, he, sub_self, map_zero]

omit [FiniteDimensional ℝ V] in
theorem eigenvalue_neg {x : V} (hx : x ∈ P.osc) (hn : x ≠ 0) {r : ℝ}
    (he : P.total (P.total x) = r • x) : r < 0 := by
  have hp := P.definite_osc hx hn
  have hn' : P.total x ≠ 0 := by
    intro h
    rw [h, map_zero, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  have hx' : P.total x ∈ P.osc :=
    P.stable_total (S := P.osc) (fun i _ => P.osc_invariant i) hx
  have hp' := P.definite_osc hx' hn'
  rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, P.skew x] at hp'
  by_contra! h
  exact hp'.not_ge (mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.mpr hp.le))

/-- A normalized canonical pair which simultaneously reduces every quadratic.
The frequencies may vanish for individual members of the family. -/
theorem common_plane {S : Submodule ℝ V} (hS : S ≤ P.osc) (hs : P.Stable S)
    (hne : S ≠ ⊥) :
    ∃ q ∈ S, ∃ p ∈ S, P.ω q p = 1 ∧
      ∀ i, ∃ a : ℝ, 0 ≤ a ∧ P.F i q = (-a) • p ∧ P.F i p = a • q := by
  obtain ⟨x,hx,hn,μ,hμ,he⟩ := P.joint_vector hS hs hne
  let r := ∑ i, μ i
  have hr : 0 < -r := neg_pos.mpr (P.eigenvalue_neg (hS hx) hn he)
  let ν := Real.sqrt (-r)
  have hv : 0 < ν := Real.sqrt_pos.mpr hr
  have hv2 : ν^2 = -r := Real.sq_sqrt hr.le
  let m := P.ω (P.total x) x
  have hm : 0 < m := P.definite_osc (hS hx) hn
  let α := Real.sqrt (ν/m)
  have hα : α^2 = ν / m := Real.sq_sqrt (div_pos hv hm).le
  let q := α • x
  let p := (-α/ν) • P.total x
  have hq : q ∈ S := S.smul_mem _ hx
  have hp : p ∈ S := S.smul_mem _ (P.stable_total hs hx)
  have hqp : P.ω q p = 1 := by
    unfold q p
    rw [map_smul P.ω, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, P.skew x]
    change α * (-α/ν * -m) = 1
    calc
      _ = α^2 * m / ν := by ring
      _ = 1 := by rw [hα, div_mul_cancel₀ ν hm.ne', div_self hv.ne']
  refine ⟨q,hq,p,hp,hqp,?_⟩
  intro i
  let a := -μ i / ν
  have hip : P.F i p = a • q := by
    unfold p q a
    rw [map_smul, ← P.total_commute, hμ i, smul_smul, smul_smul]
    congr 1
    ring
  have hiq : P.F i q = (-a) • p := by
    apply P.osc_total_inj (hS (hs i q hq)) (hS (S.smul_mem _ hp))
    unfold p q a
    rw [map_smul, map_smul, hμ i, map_smul, map_smul, he,
      smul_smul, smul_smul, smul_smul]
    congr 1
    change α * μ i = -(-μ i / ν) * (-α / ν) * r
    rw [show r = -(ν^2) by linarith only [hv2]]
    field_simp
  have hnna := P.pos i p
  rw [hip, map_smul P.ω, LinearMap.smul_apply, smul_eq_mul, hqp, mul_one] at hnna
  exact ⟨a,hnna,hiq,hip⟩

#print axioms one_eigen
#print axioms joint_vector
#print axioms common_plane
end Flandrin.FixedCount.Pencil
