module
public import OvalSpectrum

@[expose] public section

/-! The reverse spectral comparison for the physical upper excess. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

private theorem extremal_sign {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A) :
    ‖A‖ ∈ spectrum ℝ A ∨ -‖A‖ ∈ spectrum ℝ A := by
  have : Nontrivial WaveSpace := ⟨coherentState (h := 1) zero_lt_one 0, 0,
    norm_pos_iff.mp (by rw [coherentState_norm]; exact zero_lt_one)⟩
  simp_rw [← spectrum.algebraMap_mem_iff ℂ (R := ℝ), spectrum, mem_compl_iff, map_neg]
  by_contra! hn
  obtain ⟨e,he,he'⟩ := A.abs_rayleighQuotient_le_of_norm_mem_resolventSet hn.1 hn.2
  have hbound : ‖A‖ ≤ ‖A‖ - e :=
    (A.norm_eq_iSup_rayleighQuotient ha.isSymmetric).trans_le (ciSup_le he')
  linarith

/-- Every Rayleigh quotient is bounded above by the upper edge of the real
spectrum. Shift by the norm to avoid selecting the wrong spectral endpoint. -/
theorem wave_form_le_spectral_edge {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A)
    (f : WaveSpace) :
    (inner ℂ f (A f)).re ≤ sSup (spectrum ℝ A) * ‖f‖^2 := by
  let B := algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) ‖A‖ + A
  have hb : IsSelfAdjoint B := by
    change B.adjoint = B
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) ‖A‖ v + A v) u =
      inner ℂ v (algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) ‖A‖ u + A u)
    rw [ContinuousLinearMap.algebraMap_apply, ContinuousLinearMap.algebraMap_apply,
      inner_add_left, inner_add_right, inner_smul_left_eq_star_smul,
      inner_smul_right_eq_smul]
    exact congrArg (_ + ·) (ha.isSymmetric v u)
  have hm {r : ℝ} (hr : r ∈ spectrum ℝ B) : r - ‖A‖ ∈ spectrum ℝ A := by
    rw [sub_eq_add_neg, spectrum.add_mem_iff, map_neg, neg_neg]
    exact hr
  have htop : ‖B‖ - ‖A‖ ∈ spectrum ℝ A := by
    rcases extremal_sign hb with h | h
    · exact hm h
    · have hn := spectrum.norm_le_norm_of_mem (hm h)
      rw [Real.norm_eq_abs] at hn
      have he : ‖B‖ = -‖B‖ := by linarith [(abs_le.mp hn).1, norm_nonneg B]
      rw [he]
      exact hm h
  have hf : (inner ℂ f (B f)).re ≤ ‖B‖ * ‖f‖^2 := calc
    _ ≤ ‖f‖ * ‖B f‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖f‖ * (‖B‖ * ‖f‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring
  have he := le_csSup (spectrum.isCompact ℝ A).bddAbove htop
  have heq : (inner ℂ f (B f)).re = ‖A‖ * ‖f‖^2 + (inner ℂ f (A f)).re := by
    change (inner ℂ f (algebraMap ℝ (WaveSpace →L[ℂ] WaveSpace) ‖A‖ f + A f)).re = _
    rw [ContinuousLinearMap.algebraMap_apply, inner_add_right,
      Complex.add_re, inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul,
      inner_self_eq_norm_sq_to_K]
    change ‖A‖ * (((‖f‖ : ℂ)^2).re) + _ = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [heq] at hf
  exact le_trans (show (inner ℂ f (A f)).re ≤ (‖B‖ - ‖A‖) * ‖f‖^2 by linarith)
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

variable {K : Set ℂ} {h : ℝ}

/-- The positive excess is the least nonnegative uniform error in the physical
quadratic-form bound, with no regularity or convexity hypothesis. -/
theorem localizationExcess_le_iff (hh : 0 < h) (hk : IsCompact K) {E : ℝ} :
    localizationExcess hh hk ≤ E ↔ 0 ≤ E ∧
      ∀ f : WaveSpace, (∫ z in K, wignerLp h f f z).re ≤ (1 + E) * ‖f‖^2 := by
  constructor
  · intro he
    obtain ⟨hmax,hE⟩ := max_le_iff.mp he
    refine ⟨hE, fun f => ?_⟩
    rw [← localization_inner hh hk]
    apply (wave_form_le_spectral_edge (localization_selfAdjoint hh hk) f).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rintro ⟨hE,hb⟩
    refine localizationExcess_le hh hk hE (fun f => ?_)
    rw [localization_inner]
    exact hb f

/-- Positivity after adding the spectral excess to the complement. -/
theorem localization_complement_nonneg (hh : 0 < h) (hk : IsCompact K)
    (f : WaveSpace) :
    0 ≤ (‖f‖^2 - (∫ z in K, wignerLp h f f z).re) + localizationExcess hh hk * ‖f‖^2 := by
  linarith [((localizationExcess_le_iff hh hk).mp le_rfl).2 f]

#print axioms wave_form_le_spectral_edge
#print axioms localizationExcess_le_iff
#print axioms localization_complement_nonneg
end Wigner.Oval
