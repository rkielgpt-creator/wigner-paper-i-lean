module
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import WignerPaperOneStripSpectralEdgeDot
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

/-!
# Paper I, Theorem 3.1: typed canonical strip conclusion

The literal bounded multiplier at angle zero represents the strip on
Schwartz wave pairs. Its real-valued indicator gives self-adjointness
by the actual integral formula. The already-staged Rayleigh inequality
is converted into the Loewner operator order, and the real spectrum
is identified with the real part of the complex self-adjoint spectrum.
The non-null finite subinterval premise remains exactly the canonical
positive-length strip input. This file neither establishes the cited
general bound for arbitrary convex regions nor assumes an arbitrary
all-L² Wigner integral. Source-only pending native verification.
-/

noncomputable section
namespace Wigner.PaperOne.SpectralEdge
open Real MeasureTheory Set Wigner.Fock
open scoped SchwartzMap ComplexConjugate

/-- Actual self-adjointness of the canonical position indicator
multiplier, not the abstract existence of an operator for all regions. -/
theorem canonicalStrip_selfAdjoint_dot {J : Set ℝ} (hJ : MeasurableSet J) :
    IsSelfAdjoint (canonicalStripOperator hJ) := by
  change (canonicalStripOperator hJ).adjoint = canonicalStripOperator hJ
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (canonicalStripOperator hJ g) f]
  unfold canonicalStripOperator
  rw [ridgeOperator_inner, ridgeOperator_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ J
  · simp [stripSymbol, hq, mul_comm]
  · simp [stripSymbol, hq]

/-- Exact equivalence between the real Rayleigh upper-one inequality
and the typed operator inequality for a bounded self-adjoint wave
operator. It introduces no extra spectral assumption. -/
theorem selfAdjoint_rayleighCap_iff_le_one_dot
    (A : WaveSpace →L[ℂ] WaveSpace) (hself : IsSelfAdjoint A) :
    (∀ v : WaveSpace, (inner ℂ v (A v)).re ≤ ‖v‖^2) ↔ A ≤ 1 := by
  have hS : IsSelfAdjoint (1 - A) := by
    change ContinuousLinearMap.adjoint (1-A) = 1-A
    have hAdj : ContinuousLinearMap.adjoint A = A := hself
    rw [map_sub, ContinuousLinearMap.adjoint_one, hAdj]
  constructor
  · intro hcap
    apply ContinuousLinearMap.le_def.mpr
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨hS, ?_⟩
    intro v
    change 0 ≤ RCLike.re (inner ℂ ((1-A) v) v)
    rw [inner_re_symm]
    change 0 ≤ (inner ℂ v (v-A v)).re
    have hn : (inner ℂ v v).re = ‖v‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [inner_sub_right, Complex.sub_re, hn]
    exact sub_nonneg.mpr (hcap v)
  · intro hle v
    have hp := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right v
    change 0 ≤ (inner ℂ v (v-A v)).re at hp
    have hn : (inner ℂ v v).re = ‖v‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    rw [inner_sub_right, Complex.sub_re, hn] at hp
    exact sub_nonneg.mp hp

/-- Literal real spectral restriction: for a self-adjoint bounded
operator the whole complex spectrum is the real spectrum embedded in
ℂ, and taking real parts recovers it. -/
theorem selfAdjoint_spectrum_real_restriction_dot
    (A : WaveSpace →L[ℂ] WaveSpace) (hself : IsSelfAdjoint A) :
    spectrum ℂ A = (algebraMap ℝ ℂ) '' spectrum ℝ A ∧
      Complex.re '' spectrum ℂ A = spectrum ℝ A := by
  exact ⟨hself.spectrumRestricts.algebraMap_image.symm,
    hself.spectrumRestricts.image⟩

/-- The precise typed canonical strip alternative from Theorem 3.1.
The spectral point one is in the actual complex spectrum and the
supremum of its real parts equals one. -/
theorem canonicalStrip_typed_edge_dot {J : Set ℝ} (hJ : MeasurableSet J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J) :
    IsSelfAdjoint (canonicalStripOperator hJ) ∧
      canonicalStripOperator hJ ≤ 1 ∧
      sSup (Complex.re '' spectrum ℂ (canonicalStripOperator hJ)) = 1 ∧
      (1 : ℂ) ∈ spectrum ℂ (canonicalStripOperator hJ) := by
  let A := canonicalStripOperator hJ
  have hself : IsSelfAdjoint A := canonicalStrip_selfAdjoint_dot hJ
  obtain ⟨hcap, hedge, hmem⟩ := canonicalStrip_spectral_edge_one hJ hab hsub
  have hr := (selfAdjoint_spectrum_real_restriction_dot A hself).2
  refine ⟨hself, (selfAdjoint_rayleighCap_iff_le_one_dot A hself).mp hcap, ?_, ?_⟩
  · change sSup (Complex.re '' spectrum ℂ A) = 1
    rw [hr]
    exact hedge
  · change (1 : ℂ) ∈ spectrum ℂ A
    simpa only [map_one] using spectrum.algebraMap_mem ℂ hmem

/-- A bounded operator representing the exact physical strip Schwartz
pairing is the canonical multiplier, hence has the typed conclusion.
No additional self-adjointness hypothesis on the representative is
needed in this canonical case. -/
theorem actualStrip_typed_edge_dot {J : Set ℝ} (hJ : MeasurableSet J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J)
    (A : WaveSpace →L[ℂ] WaveSpace)
    (hA : ∀ u v : 𝓢(ℝ, ℂ), inner ℂ (v.toLp 2) (A (u.toLp 2)) =
      ∫ z in stripRegion J, wignerLp 1 (u.toLp 2) (v.toLp 2) z) :
    IsSelfAdjoint A ∧ A ≤ 1 ∧
      sSup (Complex.re '' spectrum ℂ A) = 1 ∧ (1 : ℂ) ∈ spectrum ℂ A := by
  have hEq : A = canonicalStripOperator hJ := by
    unfold canonicalStripOperator
    apply ridgeOperator_unique
    intro u v
    exact (hA u v).trans ((canonicalStrip_pairing hJ u v).symm.trans
      (ridgeOperator_plane (stripSymbol_measurable hJ) (stripSymbol_bound J) one_pos 0 u v))
  rw [hEq]
  exact canonicalStrip_typed_edge_dot hJ hab hsub

#print axioms canonicalStrip_selfAdjoint_dot
#print axioms selfAdjoint_rayleighCap_iff_le_one_dot
#print axioms selfAdjoint_spectrum_real_restriction_dot
#print axioms canonicalStrip_typed_edge_dot
#print axioms actualStrip_typed_edge_dot

end Wigner.PaperOne.SpectralEdge
