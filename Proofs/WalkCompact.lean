module
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Compactness, norm control and detection of the upper edge

OUR-ADAPTATION by Ryan Kielhorn's Lean team of the bounded planar team's
`walk.tex` (d453a6b7, lines 53-57 and 99-101).
-/

noncomputable section
namespace Wigner.Walk

/-- A positive strict lower bound on the real spectral supremum gives a
nonzero spectral value. Compactness turns it into an eigenvalue. -/
theorem exists_unit_eigenvector_above {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hc : IsCompactOperator A)
    {r : ℝ} (hr : 0 < r) (hrA : r < sSup (spectrum ℝ A)) :
    ∃ μ : ℝ, r < μ ∧ ∃ u : H, ‖u‖ = 1 ∧ A u = μ • u := by
  have hne : (spectrum ℝ A).Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty] at hrA
    exact hr.not_ge hrA.le
  obtain ⟨μ, hμ, hlt⟩ := exists_lt_of_lt_csSup hne hrA
  have hm : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.trans hlt).ne'
  have he := (hc.hasEigenvalue_iff_mem_spectrum hm).mpr ((spectrum.algebraMap_mem_iff ℂ).mpr hμ)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hpos := norm_pos_iff.mpr hv.2
  have hav : A v = (μ : ℂ) • v := hv.apply_eq_smul
  refine ⟨μ, hlt, ((‖v‖ : ℂ)⁻¹) • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [map_smul, hav, ← Complex.coe_smul μ, smul_comm]

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite sum of columns has operator norm at most its Hilbert-Schmidt norm,
by Cauchy-Schwarz and Bessel's inequality. -/
private theorem finite_column_bound (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] H) (s : Finset ℕ) :
    ‖∑ i ∈ s, (innerSL ℂ (e i)).smulRight (A (e i))‖ ≤
      Real.sqrt (∑ i ∈ s, ‖A (e i)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℂ) x, map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
  rw [mul_comm _ ‖x‖]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt (e.orthonormal.sum_inner_products_le x)).trans_eq
    (Real.sqrt_sq (norm_nonneg x))

/-- Summability of the squared column norms gives an operator-norm limit
of finite rank operators, with a quantitative bound on the limit. -/
theorem compact_norm_of_column_bound [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    {A : H →L[ℂ] H} {C : ℝ} (h : ∀ s : Finset ℕ, ∑ i ∈ s, ‖A (e i)‖ ^ 2 ≤ C) :
    IsCompactOperator A ∧ ‖A‖ ≤ Real.sqrt C := by
  let T := fun i => (innerSL ℂ (e i)).smulRight (A (e i))
  have hs : Summable (fun i => ‖A (e i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) h
  have ht : Summable T := by
    refine summable_iff_vanishing_norm.mpr ?_
    intro ε hε
    obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => (finite_column_bound e A t).trans_lt ?_⟩
    exact (Real.sqrt_lt (Finset.sum_nonneg fun i _ => sq_nonneg _) hε.le).mpr
      ((Real.le_norm_self _).trans_lt (hs' t ht))
  have heq : (∑' i, T i) = A := by
    ext x
    have hx : HasSum (fun i => T i x) (A x) := by
      simpa only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        HilbertBasis.repr_apply_apply, map_smul] using (e.hasSum_repr x).mapL A
    exact (ht.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).unique hx
  have hlim : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, T i) atTop (𝓝 A) := heq ▸ ht.hasSum
  refine ⟨isCompactOperator_of_tendsto hlim ?_, le_of_tendsto hlim.norm ?_⟩
  · refine Eventually.of_forall fun s => ?_
    change (∑ i ∈ s, T i) ∈ compactOperator (RingHom.id ℂ) H H
    refine Submodule.sum_mem _ fun i _ => ?_
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (e i))).continuous_comp
      (g := fun c : ℂ => c • A (e i)) (continuous_id.smul continuous_const)
  · exact Eventually.of_forall fun s =>
      (finite_column_bound e A s).trans (Real.sqrt_le_sqrt (h s))

#print axioms exists_unit_eigenvector_above
#print axioms compact_norm_of_column_bound

end Wigner.Walk
