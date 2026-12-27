module
public import WignerSupplementOneParameterAnalyticGermDot
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Module
open scoped Topology BigOperators

theorem realAnalyticGerm_nonzero_of_finite_order_dot {p : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f p) (h : analyticOrderAt f p ≠ ⊤) :
    realAnalyticGermOfDot p f hf ≠ 0 := by
  intro hzero
  apply h
  apply analyticOrderAt_eq_top.mpr
  have heq := congrArg (fun y : RealAnalyticGermDot p => y.1) hzero
  change (f : Germ (𝓝 p) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝 p) ℝ) at heq
  exact Germ.coe_eq.mp heq

/-- Analytic germs in one real variable form a domain. The ambient ring of
all function germs need not be a domain; we use the actual analytic order
multiplication theorem rather than inheriting the wrong property. -/
theorem realAnalyticGerm_domain_dot (p : ℝ) : IsDomain (RealAnalyticGermDot p) := by
  classical
  apply (isDomain_iff_noZeroDivisors_and_nontrivial (RealAnalyticGermDot p)).mpr
  refine ⟨?_,inferInstance⟩
  constructor
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  by_contra hb
  obtain ⟨f,hf,rfl⟩ := realAnalyticGerm_rep_dot p a
  obtain ⟨g,hg,rfl⟩ := realAnalyticGerm_rep_dot p b
  have hfo := realAnalyticGerm_nonzero_order_dot hf ha
  have hgo := realAnalyticGerm_nonzero_order_dot hg hb
  have hfg : analyticOrderAt (f * g) p ≠ ⊤ := by
    rw [analyticOrderAt_mul hf hg,← Nat.cast_analyticOrderNatAt hfo,
      ← Nat.cast_analyticOrderNatAt hgo,← ENat.natCast_add]
    exact ENat.natCast_ne_top _
  apply realAnalyticGerm_nonzero_of_finite_order_dot (hf.mul hg) hfg
  exact hab

theorem realAnalyticGerm_PID_dot (p : ℝ) :
    IsPrincipalIdealRing (RealAnalyticGermDot p) :=
  ⟨fun I => ⟨realAnalyticGerm_principal_dot p I⟩⟩

/-- The native Smith-normal-form theorem is applied to the actual univariate
analytic germ ring, and to an arbitrary submodule of the finite free
coordinate module. Its intrinsic rank is allowed to be less than the
ambient dimension. -/
def oneParameterGermSmithDot (p : ℝ) (m : ℕ)
    (N : Submodule (RealAnalyticGermDot p) (Fin m → RealAnalyticGermDot p)) :
    Σ n : ℕ, Basis.SmithNormalForm N (Fin m) n := by
  letI : IsDomain (RealAnalyticGermDot p) := realAnalyticGerm_domain_dot p
  letI : IsPrincipalIdealRing (RealAnalyticGermDot p) := realAnalyticGerm_PID_dot p
  exact N.smithNormalForm (Pi.basisFun (RealAnalyticGermDot p) (Fin m))

section Smith
variable {p : ℝ} {m n : ℕ}
variable {N : Submodule (RealAnalyticGermDot p) (Fin m → RealAnalyticGermDot p)}
variable (snf : Basis.SmithNormalForm N (Fin m) n)

theorem oneParameterGermSmith_diagonal_nonzero_dot (i : Fin n) : snf.a i ≠ 0 := by
  intro h
  have hz : (snf.bN i : Fin m → RealAnalyticGermDot p) = 0 := by
    rw [snf.snf,h,zero_smul]
  apply snf.bN.ne_zero i
  exact Subtype.ext hz

/-- Each nonzero diagonal entry is an actual centered power times an
analytic unit in a neighborhood of the parameter base point. Its order
can be positive, precisely the situation where numerical rank drops. -/
theorem oneParameterGermSmith_diagonal_factor_dot (i : Fin n) :
    ∃ (f : ℝ → ℝ) (hf : AnalyticAt ℝ f p),
      realAnalyticGermOfDot p f hf = snf.a i ∧
      ∃ (d : ℕ) (u : ℝ → ℝ), AnalyticAt ℝ u p ∧ u p ≠ 0 ∧
        f =ᶠ[𝓝 p] fun x => (x-p)^d * u x := by
  obtain ⟨f,hf,hrep⟩ := realAnalyticGerm_rep_dot p (snf.a i)
  have hn : realAnalyticGermOfDot p f hf ≠ 0 := by
    rw [hrep]
    exact oneParameterGermSmith_diagonal_nonzero_dot snf i
  obtain ⟨u,hu,hu0, heq⟩ := hf.analyticOrderAt_ne_top.mp
    (realAnalyticGerm_nonzero_order_dot hf hn)
  refine ⟨f,hf,hrep,analyticOrderNatAt f p,u,hu,hu0,?_⟩
  simpa only [smul_eq_mul] using heq

/-- Membership in the generated module is exactly finite coordinatewise
analytic divisibility, together with zero on the coordinates outside the
intrinsic rank. No determinant is divided by at a rank drop. -/
theorem oneParameterGermSmith_mem_iff_dot (x : Fin m → RealAnalyticGermDot p) :
    x ∈ N ↔
      (∀ i : Fin n, snf.a i ∣ snf.bM.repr x (snf.f i)) ∧
      (∀ k : Fin m, k ∉ Set.range snf.f → snf.bM.repr x k = 0) := by
  classical
  constructor
  · intro hx
    let y : N := ⟨x,hx⟩
    refine ⟨?_,?_⟩
    · intro i
      refine ⟨snf.bN.repr y i,?_⟩
      have heq := congrFun (snf.repr_comp_embedding_eq_smul y) i
      exact heq
    · intro k hk
      exact snf.repr_eq_zero_of_notMem_range y hk
  · rintro ⟨hdvd,hzero⟩
    let c (i : Fin n) : RealAnalyticGermDot p := (hdvd i).choose
    have hc (i : Fin n) : snf.bM.repr x (snf.f i) = snf.a i * c i :=
      (hdvd i).choose_spec
    let y : N := ∑ i, c i • snf.bN i
    have hrepr (i : Fin n) : snf.bN.repr y i = c i :=
      congrFun (snf.bN.repr_sum_self c) i
    have hy : (y : Fin m → RealAnalyticGermDot p) = x := by
      apply snf.bM.repr.injective
      ext k
      by_cases hk : k ∈ Set.range snf.f
      · obtain ⟨i,rfl⟩ := hk
        rw [snf.repr_apply_embedding_eq_repr_smul]
        simp only [map_smul,smul_apply,smul_eq_mul,hrepr]
        exact congrArg (fun z : RealAnalyticGermDot p => z.1) (hc i).symm
      · rw [snf.repr_eq_zero_of_notMem_range y hk,hzero k hk]
    rw [← hy]
    exact y.property

end Smith

#check realAnalyticGerm_nonzero_of_finite_order_dot
#print axioms realAnalyticGerm_nonzero_of_finite_order_dot
#check realAnalyticGerm_domain_dot
#print axioms realAnalyticGerm_domain_dot
#check realAnalyticGerm_PID_dot
#print axioms realAnalyticGerm_PID_dot
#check oneParameterGermSmithDot
#print axioms oneParameterGermSmithDot
#check oneParameterGermSmith_diagonal_nonzero_dot
#print axioms oneParameterGermSmith_diagonal_nonzero_dot
#check oneParameterGermSmith_diagonal_factor_dot
#print axioms oneParameterGermSmith_diagonal_factor_dot
#check oneParameterGermSmith_mem_iff_dot
#print axioms oneParameterGermSmith_mem_iff_dot

end Wigner.Supplement51.Parametric
