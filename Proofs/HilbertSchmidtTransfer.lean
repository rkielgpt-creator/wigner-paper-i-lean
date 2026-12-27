module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

@[expose] public section

/-!
# Hilbert-Schmidt transfer for the Airy trace law

Formalization of the operator comparison in §4 of the PNP transfer note
`research/2026-12-26-wigner-arbitrary-convex-airy-stitched-transfer.md`
(5169dbd9). This uses the classical double eigenbasis proof. The trace
asymptotic also needs the geometric and model estimates from that note.

We use extended nonnegative squared norms, so an operator outside the
Hilbert-Schmidt class has value infinity. No trace-class input, common
spectral interval, or finite-dimensional restriction is needed.
-/

noncomputable section
namespace Wigner.Airy
open scoped NNReal ENNReal InnerProductSpace ComplexConjugate ContinuousFunctionalCalculus
open Module Module.End Filter

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} {A B : H →L[ℂ] H}

/-- Squared Hilbert-Schmidt norm computed in a specified basis. -/
def hsSq (e : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ‖T (e i)‖ₑ ^ 2

/-- Parseval in the output variable, with no summability assumption. -/
theorem hsSq_matrix (e : HilbertBasis ι ℂ H) (v : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) :
    hsSq e T = ∑' i, ∑' j, ‖⟪v j, T (e i)⟫_ℂ‖ₑ ^ 2 := by
  simp only [hsSq, v.tsum_eNorm_inner_sq]

variable [CompleteSpace H]

theorem hsSq_adjoint (e : HilbertBasis ι ℂ H) (v : HilbertBasis κ ℂ H) (T : H →L[ℂ] H) :
    hsSq e T = hsSq v (ContinuousLinearMap.adjoint T) := by
  rw [hsSq_matrix e v, hsSq_matrix v e, tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, eNorm_eq_iff_norm_eq.mpr (norm_inner_symm _ _)]

/-- The column sum does not depend on the choice of input basis. -/
theorem hsSq_basis_independent (e : HilbertBasis ι ℂ H) (v : HilbertBasis κ ℂ H)
    (T : H →L[ℂ] H) : hsSq e T = hsSq v T :=
  (hsSq_adjoint e e T).trans (hsSq_adjoint v e T).symm

/-- An orthonormal eigenbasis including the entire kernel. Real eigenvalues are
indexed with multiplicity. No enumeration or separability is required. -/
theorem exists_eigenbasis (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) :
    ∃ (I : Type u) (e : HilbertBasis I ℂ H) (a : I → ℝ), ∀ i, A (e i) = a i • e i := by
  let V := eigenspace A.toLinearMap
  have : ∀ z, CompleteSpace (V z) := by
    intro z
    have heq : (V z : Set H) = {x : H | A x = z • x} := by
      ext x
      exact mem_eigenspace_iff
    have hclosed : IsClosed (V z : Set H) := by
      rw [heq]
      exact isClosed_eq A.continuous (continuous_const.smul continuous_id)
    exact hclosed.completeSpace_coe
  choose S b _ using fun z => exists_hilbertBasis ℂ (V z)
  let I := Σ z, ↥(S z)
  let v : I → H := fun i => (b i.1 i.2 : H)
  have hv : Orthonormal ℂ v :=
    hA.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun z => ⇑(b z)) fun z => (b z).orthonormal
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA.isSymmetric,
      ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro z
    rw [Submodule.mem_orthogonal']
    intro y hy
    let L := (innerSL ℂ x).comp (V z).subtypeL
    have hL (j : S z) : L (b z j) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
    have hsum := ((b z).hasSum_repr ⟨y, hy⟩).mapL L
    simp only [map_smul, hL, smul_zero] at hsum
    exact hsum.unique hasSum_zero
  refine ⟨I, HilbertBasis.mkOfOrthogonalEqBot hv htotal, fun i => i.1.re, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro i
  have hi : v i ∈ V i.1 := (b i.1 i.2).property
  have he : HasEigenvalue A.toLinearMap i.1 :=
    hasEigenvalue_of_hasEigenvector ⟨hi, hv.ne_zero i⟩
  have hz := Complex.conj_eq_iff_re.mp (hA.isSymmetric.conj_eigenvalue_eq_self he)
  rw [← Complex.coe_smul, hz]
  exact mem_eigenspace_iff.mp hi

/-- Polynomial induction and norm closure give the eigenvector identity for
the standard continuous functional calculus on the full Hilbert space. -/
private theorem cfcHom_on_eigenvector (hA : IsSelfAdjoint A) (r : spectrum ℝ A)
    (x : H) (hx : A x = (r : ℝ) • x) (g : C(spectrum ℝ A, ℝ)) :
    cfcHom hA g x = g r • x := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    change cfcHom hA (algebraMap ℝ _ c) x = c • x
    rw [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply]
  | id => rw [cfcHom_id]; exact hx
  | star_id => rw [map_star, cfcHom_id, hA.star_eq]; exact hx
  | add f g hf hg =>
    rw [map_add]
    change cfcHom hA f x + cfcHom hA g x = _
    rw [hf, hg, add_apply, add_smul]
  | mul f g hf hg =>
    rw [map_mul]
    change cfcHom hA f (cfcHom hA g x) = _
    rw [hg,
      ← Complex.coe_smul, map_smul, Complex.coe_smul, hf,
      mul_apply, smul_smul, mul_comm]
  | frequently g hg =>
    have hleft : Continuous fun f : C(spectrum ℝ A, ℝ) => cfcHom hA f x :=
      (cfcHom_continuous hA).clm_apply continuous_const
    have hright : Continuous fun f : C(spectrum ℝ A, ℝ) => f r • x :=
      by fun_prop
    exact tendsto_nhds_unique_of_frequently_eq (hleft.tendsto g) (hright.tendsto g) hg

theorem cfc_on_eigenvector (hA : IsSelfAdjoint A) {r : ℝ} {x : H}
    (hx : A x = r • x) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    cfc φ A x = φ r • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have he : HasEigenvalue A.toLinearMap (r : ℂ) :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (by rw [Complex.coe_smul]; exact hx), hx0⟩
  have hs : r ∈ spectrum ℝ A := by
    rw [← spectrum.algebraMap_mem_iff ℂ, ContinuousLinearMap.spectrum_eq]
    exact he.mem_spectrum
  rw [cfc_apply φ A hA hφ.continuousOn]
  exact cfcHom_on_eigenvector hA ⟨r, hs⟩ x hx _

private theorem entry_sub (hA : IsSelfAdjoint A) {x y : H} {a b : ℝ}
    (hx : A x = a • x) (hy : B y = b • y) :
    ⟪x, (A - B) y⟫_ℂ = (a - b) • ⟪x, y⟫_ℂ := by
  have hs : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA.isSymmetric x y
  change ⟪x, A y - B y⟫_ℂ = _
  rw [inner_sub_right, ← hs, hx, hy,
    ← Complex.coe_smul, ← Complex.coe_smul b, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← Complex.coe_smul (a - b), Complex.ofReal_sub, smul_eq_mul, sub_mul]

/-- Hilbert-Schmidt Lipschitz comparison for two actual compact self-adjoint
operators. In particular, finite error on the right gives finite error on
the left, with no uniform bound on either operator norm. -/
theorem hsSq_cfc_sub_le (e : HilbertBasis ι ℂ H)
    (hA : IsSelfAdjoint A) (hAc : IsCompactOperator A)
    (hB : IsSelfAdjoint B) (hBc : IsCompactOperator B)
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    hsSq e (cfc φ A - cfc φ B) ≤ (L : ℝ≥0∞) ^ 2 * hsSq e (A - B) := by
  obtain ⟨I, v, a, hv⟩ := exists_eigenbasis hA hAc
  obtain ⟨J, w, b, hw⟩ := exists_eigenbasis hB hBc
  have hp : IsSelfAdjoint (cfc φ A) := cfc_predicate φ A
  rw [hsSq_basis_independent e w, hsSq_basis_independent e w (A - B),
    hsSq_matrix w v, hsSq_matrix w v (A - B), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [entry_sub hp (cfc_on_eigenvector hA (hv i) hφ.continuous)
      (cfc_on_eigenvector hB (hw j) hφ.continuous),
    entry_sub hA (hv i) (hw j), eNorm_smul, eNorm_smul, ← mul_pow]
  apply pow_le_pow_left₀ zero_le
  rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hφ.edist_le_mul _ _) zero_le

/-- Multiplicity is counted by basis vectors, including at repeated eigenvalues. -/
structure Eigenbasis (A : H →L[ℂ] H) where
  index : Type u
  vec : HilbertBasis index ℂ H
  val : index → ℝ
  act : ∀ i, A (vec i) = val i • vec i

/-- The compact self-adjoint spectral theorem supplies the data unconditionally. -/
def diagonalize (hA : IsSelfAdjoint A) (hc : IsCompactOperator A) : Eigenbasis A :=
  Classical.choice (show Nonempty (Eigenbasis A) from by
    obtain ⟨I, e, a, he⟩ := exists_eigenbasis hA hc
    exact ⟨⟨I, e, a, he⟩⟩)

namespace Eigenbasis

/-- Weighted spectral sums do not depend on the diagonalization, even for
discontinuous or unbounded nonnegative weights. -/
theorem sum_eq (v w : Eigenbasis A) (hA : IsSelfAdjoint A) (F : ℝ → ℝ≥0∞) :
    ∑' i, F (v.val i) = ∑' j, F (w.val j) := by
  have hwgt (v w : Eigenbasis A) (i : v.index) :
      F (v.val i) = ∑' j, F (v.val i) * ‖⟪w.vec j, v.vec i⟫_ℂ‖ₑ ^ 2 := by
    have hnorm : ‖v.vec i‖ₑ = 1 := by
      rw [← eNorm_one (G := ℂ), eNorm_eq_iff_norm_eq, norm_one]
      exact v.vec.orthonormal.1 i
    rw [ENNReal.tsum_mul_left, w.vec.tsum_eNorm_inner_sq, hnorm, one_pow, mul_one]
  calc
    _ = ∑' i, ∑' j, F (v.val i) * ‖⟪w.vec j, v.vec i⟫_ℂ‖ₑ ^ 2 :=
          tsum_congr (hwgt v w)
    _ = ∑' j, ∑' i, F (w.val j) * ‖⟪v.vec i, w.vec j⟫_ℂ‖ₑ ^ 2 := by
      rw [tsum_comm]
      refine tsum_congr fun j => tsum_congr fun i => ?_
      rw [eNorm_eq_iff_norm_eq.mpr (norm_inner_symm (𝕜 := ℂ) (w.vec j) (v.vec i))]
      by_cases he : v.val i = w.val j
      · rw [he]
      have hz := entry_sub hA (v.act i) (w.act j)
      rw [sub_self, zero_apply, inner_zero_right] at hz
      have hzero := (smul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr he)
      simp [hzero]
    _ = _ := (tsum_congr (hwgt w v)).symm

/-- Number of eigenvalues in a set with multiplicity, possibly infinite. -/
def count (v : Eigenbasis A) (s : Set ℝ) : ℝ≥0∞ :=
  ((v.val ⁻¹' s).encard : ℝ≥0∞)

theorem count_eq (v w : Eigenbasis A) (hA : IsSelfAdjoint A) (s : Set ℝ) :
    v.count s = w.count s := by
  have h (v : Eigenbasis A) :
      v.count s = ∑' i, s.indicator (fun _ => (1 : ℝ≥0∞)) (v.val i) := by
    change v.count s = ∑' i, (v.val ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) i
    rw [← tsum_subtype, ENNReal.tsum_one, ENat.card_coe_set_eq]
    rfl
  rw [h v, h w]
  exact v.sum_eq w hA _

/-- A reference of norm at most M controls all eigenvalues of the actual
operator lying at least δ beyond the model interval. The proof tests the
difference on the actual eigenvectors. No compactness of B is needed. -/
theorem tail_le (v : Eigenbasis A) (e : HilbertBasis ι ℂ H)
    {M δ : ℝ} (hB : ‖B‖ ≤ M) (hδ : 0 ≤ δ) :
    v.count {x | M + δ ≤ |x|} * ENNReal.ofReal δ ^ 2 ≤ hsSq e (A - B) := by
  let s := {i | M + δ ≤ |v.val i|}
  change (s.encard : ℝ≥0∞) * ENNReal.ofReal δ ^ 2 ≤ _
  rw [← ENat.card_coe_set_eq, ← ENNReal.tsum_const, hsSq_basis_independent e v.vec]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun i => i ∈ s))
    (fun i => ‖(A - B) (v.vec i)‖ₑ ^ 2))
  apply tsum_le_tsum
  intro i
  apply pow_le_pow_left₀ zero_le
  rw [← Real.eNorm_of_nonneg hδ, eNorm_le_iff_norm_le, Real.norm_eq_abs, abs_of_nonneg hδ]
  change δ ≤ ‖A (v.vec i) - B (v.vec i)‖
  refine le_trans ?_ (norm_sub_norm_le _ _)
  have hnorm := v.vec.orthonormal.1 i
  have hle := B.le_opNorm (v.vec i)
  rw [hnorm, mul_one] at hle
  rw [v.act, norm_smul, hnorm, mul_one, Real.norm_eq_abs]
  exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans
    ((add_le_add_left (hle.trans hB) δ).trans i.property))

end Eigenbasis

/-- Weighted spectral mass equals the Hilbert-Schmidt square of the genuine
functional calculus. This is the square-test trace in the transfer step. -/
theorem hsSq_cfc_eq_sum (e : HilbertBasis ι ℂ H) (hA : IsSelfAdjoint A)
    (v : Eigenbasis A) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    hsSq e (cfc φ A) = ∑' i, ‖φ (v.val i)‖ₑ ^ 2 := by
  rw [hsSq_basis_independent e v.vec]
  refine tsum_congr fun i => ?_
  have hnorm : ‖v.vec i‖ₑ = 1 := by
    rw [← eNorm_one (G := ℂ), eNorm_eq_iff_norm_eq, norm_one]
    exact v.vec.orthonormal.1 i
  rw [cfc_on_eigenvector hA (v.act i) hφ, eNorm_smul, hnorm, mul_one]

/-- The stitched reference may depend on the tolerance (hence on both
truncation parameters). If it admits arbitrarily small normalized squared
Hilbert-Schmidt error with a common norm bound M, then the normalized
number of outliers past M+1 tends to zero. The normalization `u R` in the
application is the reciprocal of the trace scale. -/
theorem escaping_count_tendsto_zero {α : Type*} {l : Filter α}
    (e : HilbertBasis ι ℂ H) (T : α → H →L[ℂ] H)
    (hT : ∀ R, IsSelfAdjoint (T R)) (hc : ∀ R, IsCompactOperator (T R))
    {M : ℝ} {u : α → ℝ≥0∞}
    (hclose : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ R in l,
      ∃ Z : H →L[ℂ] H, ‖Z‖ ≤ M ∧ u R * hsSq e (T R - Z) ≤ ε) :
    Tendsto (fun R => u R * (diagonalize (hT R) (hc R)).count {x | M + 1 ≤ |x|})
      l (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  filter_upwards [hclose ε hε] with R hR
  obtain ⟨Z, hZ, hz⟩ := hR
  have h := (diagonalize (hT R) (hc R)).tail_le e hZ (zero_le_one' ℝ)
  rw [ENNReal.ofReal_one, one_pow, mul_one] at h
  exact (mul_le_mul_of_nonneg_left h zero_le).trans hz

end Wigner.Airy

#print axioms Wigner.Airy.hsSq_basis_independent
#print axioms Wigner.Airy.exists_eigenbasis
#print axioms Wigner.Airy.cfc_on_eigenvector
#print axioms Wigner.Airy.hsSq_cfc_sub_le
#print axioms Wigner.Airy.Eigenbasis.count_eq
#print axioms Wigner.Airy.Eigenbasis.tail_le
#print axioms Wigner.Airy.hsSq_cfc_eq_sum
#print axioms Wigner.Airy.escaping_count_tendsto_zero
