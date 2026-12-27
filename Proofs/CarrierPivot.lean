module
public import CarrierEstimate
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Extension of a negative orthonormal family

Paper I, Lemma 3.4. If the family is not maximal, there is a strictly
negative direction in its orthogonal complement. Its projection can be
approximated using any dense set of test vectors.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology
open scoped ComplexConjugate

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {e : Fin n → E}

theorem exists_negative_perp (h : ¬ IndexLE B n) (e : Fin n → E) :
    ∃ x, (B x x).re < 0 ∧ ∀ i, B x (e i) = 0 := by
  unfold IndexLE at h
  push Not at h
  obtain ⟨u, hu, hn⟩ := h
  let L : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => B.flip (e i)
  have hni : ¬ Set.InjOn L (Submodule.span ℂ (Set.range u)) := by
    intro hi
    have hh := (hu.map_injOn L hi).fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hh
    exact Nat.not_succ_le_self n hh
  unfold Set.InjOn at hni
  push Not at hni
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hni
  refine ⟨x-y, hn _ (Submodule.sub_mem _ hx hy) (sub_ne_zero.mpr hne), ?_⟩
  intro i
  change L (x-y) i = 0
  rw [map_sub, hxy, sub_self, Pi.zero_apply]

/-- Normalize a negative direction for a Hermitian form linear on the left. -/
def pivotScale (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (x : E) : ℂ :=
  ↑((Real.sqrt (-(B x x).re))⁻¹)

private theorem pivot_unit (hB : ∀ x y, B y x = conj (B x y)) {x : E}
    (hx : (B x x).re < 0) :
    B (pivotScale B x • x) (pivotScale B x • x) = -1 := by
  have hr := Complex.conj_eq_iff_re.mp (hB x x).symm
  have hs : (Real.sqrt (-(B x x).re)) ^ 2 = -(B x x).re :=
    Real.sq_sqrt (neg_pos.mpr hx).le
  have he : (Real.sqrt (-(B x x).re))⁻¹ *
      ((Real.sqrt (-(B x x).re))⁻¹ * (B x x).re) = -1 := by
    rw [← mul_assoc, ← mul_inv, ← sq, hs, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]
  rw [map_smul B, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, smul_eq_mul,
    pivotScale, Complex.conj_ofReal]
  simpa only [Complex.ofReal_mul, hr, Complex.ofReal_neg, Complex.ofReal_one]
    using congrArg Complex.ofReal he

theorem add_negative_pivot (hB : ∀ x y, B y x = conj (B x y))
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0) (u : E)
    (hu : (B (remainder B e u) (remainder B e u)).re < 0) :
    let x := remainder B e u
    let v := Fin.cons (pivotScale B x • x) e
    ∀ i j, B (v i) (v j) = if i = j then -1 else 0 := by
  intro x v i j
  have ho (l : Fin n) : B (pivotScale B x • x) (e l) = 0 := by
    rw [map_smul, LinearMap.smul_apply, remainder_orthogonal he u, smul_zero]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa only [v,Fin.cons_zero, ite_true] using pivot_unit hB hu
  · simp only [v,Fin.cons_zero,Fin.cons_succ,ho,Ne.symm (Fin.succ_ne_zero _),ite_false]
  · simp only [v,Fin.cons_zero, Fin.cons_succ]
    rw [hB (pivotScale B x • x), ho]
    simp
  · simp [v,he]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

theorem exists_negative_dense_pivot (h : ¬ IndexLE B n) (e : Fin n → E)
    (hc : Continuous (fun t : E × E => B t.1 t.2)) {D : Set E} (hd : Dense D) :
    ∃ y ∈ D, (B (remainder B e y) (remainder B e y)).re < 0 := by
  have hr : Continuous (remainder B e) := by
    unfold remainder
    exact continuous_id.add (continuous_finsetSum _ fun i _ =>
      (hc.comp (continuous_id.prodMk continuous_const)).smul continuous_const)
  apply hd.exists_mem_open (isOpen_lt
    (Complex.continuous_re.comp (hc.comp (hr.prodMk hr))) continuous_const)
  obtain ⟨x,hx,ho⟩ := exists_negative_perp h e
  have ht : remainder B e x = x := by simp [remainder,ho]
  refine ⟨x, ?_⟩
  change (B (remainder B e x) (remainder B e x)).re < 0
  rwa [ht]

#print axioms exists_negative_dense_pivot
#print axioms add_negative_pivot
end Wigner.NegativeCorrection
