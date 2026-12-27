module
public import CoherentSegmentGlobal
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-! Self-adjointness and the spectral upper edge of the actual planar localization.
The spectral comparison uses invertibility outside the numerical half-plane.
It applies at every spectral point, including those without an eigenvector. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate NNReal

variable {K : Set ℂ} {h : ℝ}

theorem localization_selfAdjoint (hh : 0 < h) (hk : IsCompact K) :
    IsSelfAdjoint (localization hh hk) := by
  change (localization hh hk).adjoint = _
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (localization hh hk g) f,
    localization_inner, localization_inner, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun z => (wignerLp_swap h g f z).symm)

private theorem wave_isUnit {A : WaveSpace →L[ℂ] WaveSpace} {c : ℝ} (hc : 0 < c)
    (hb : ∀ f, c * ‖f‖^2 ≤ ‖inner ℂ f (A f)‖) : IsUnit A := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, A.bijective_iff_dense_range_and_antilipschitz]
  constructor
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    by_contra hne
    have he : inner ℂ (A f) f = 0 := hf (A f) ⟨f,rfl⟩
    have hbound := hb f
    rw [norm_inner_symm, he, norm_zero] at hbound
    exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hne) 2)).not_ge hbound
  · refine ⟨⟨c⁻¹,by positivity⟩, A.antilipschitz_of_bound ?_⟩
    intro f
    change ‖f‖ ≤ c⁻¹ * ‖A f‖
    rw [← mul_le_mul_iff_right₀ hc, mul_inv_cancel_left₀ hc.ne']
    by_cases h0 : f = 0
    · simp [h0]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
    rw [show ‖f‖*(c*‖f‖) = c*‖f‖^2 by ring]
    exact (hb f).trans (norm_inner_le_norm _ _)

private theorem shifted_diagonal (A : WaveSpace →L[ℂ] WaveSpace) (z : ℂ) (f : WaveSpace) :
    inner ℂ f ((algebraMap ℂ (WaveSpace →L[ℂ] WaveSpace) z - A) f) =
      z * (↑(‖f‖^2) : ℂ) - inner ℂ f (A f) := by
  change inner ℂ f (algebraMap ℂ (WaveSpace →L[ℂ] WaveSpace) z f - A f) = _
  rw [ContinuousLinearMap.algebraMap_apply, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Complex spectrum restricted by the numerical range. -/
theorem wave_spectrum_le {A : WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
    (hb : ∀ f, (inner ℂ f (A f)).re ≤ M * ‖f‖^2) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    z.re ≤ M := by
  by_contra! hgt
  refine (spectrum.notMem_iff.mpr (wave_isUnit (A := algebraMap ℂ _ z - A)
    (sub_pos.mpr hgt) ?_)) hz
  intro f
  rw [shifted_diagonal]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero]
  linarith only [hb f]

theorem wave_spectrum_real {A : WaveSpace →L[ℂ] WaveSpace} (ha : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 := by
  by_contra hne
  refine (spectrum.notMem_iff.mpr (wave_isUnit (A := algebraMap ℂ _ z - A)
    (abs_pos.mpr hne) ?_)) hz
  intro f
  have hi : (inner ℂ f (A f)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm]
    exact ha.isSymmetric f f
  rw [shifted_diagonal]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im, hi, sub_zero, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, abs_mul, abs_of_nonneg (sq_nonneg ‖f‖)]

theorem localization_spectrum_nonempty (hh : 0 < h) (hk : IsCompact K) :
    (spectrum ℝ (localization hh hk)).Nonempty := by
  have : Nontrivial WaveSpace := ⟨coherentState hh 0, 0, norm_pos_iff.mp
    (by rw [coherentState_norm]; exact zero_lt_one)⟩
  let A := localization hh hk
  by_contra hne
  have hn (r : ℝ) : algebraMap ℝ ℂ r ∈ resolventSet ℂ A := by
    by_contra hm
    exact hne ⟨r, (spectrum.algebraMap_mem_iff ℂ).mp hm⟩
  obtain ⟨e,he,he'⟩ := A.abs_rayleighQuotient_le_of_norm_mem_resolventSet (hn ‖A‖)
    (by rw [← map_neg]; exact hn _)
  have hbound : ‖A‖ ≤ ‖A‖ - e :=
    (A.norm_eq_iSup_rayleighQuotient (localization_selfAdjoint hh hk).isSymmetric).trans_le
      (ciSup_le he')
  linarith

/-- The supremum in this upper excess is a point of the real spectrum. -/
def localizationExcess (hh : 0 < h) (hk : IsCompact K) : ℝ :=
  max (sSup (spectrum ℝ (localization hh hk)) - 1) 0

theorem localization_spectral_edge (hh : 0 < h) (hk : IsCompact K) :
    sSup (spectrum ℝ (localization hh hk)) ∈ spectrum ℝ (localization hh hk) :=
  (spectrum.isCompact ℝ _).sSup_mem (localization_spectrum_nonempty hh hk)

theorem localizationExcess_le (hh : 0 < h) (hk : IsCompact K) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ f, (inner ℂ f (localization hh hk f)).re ≤ (1 + E) * ‖f‖^2) :
    localizationExcess hh hk ≤ E := by
  have he := wave_spectrum_le hb (spectrum.algebraMap_mem ℂ (localization_spectral_edge hh hk))
  change sSup (spectrum ℝ (localization hh hk)) ≤ 1 + E at he
  exact max_le (by linarith) hE

#print axioms localization_selfAdjoint
#print axioms wave_spectrum_le
#print axioms wave_spectrum_real
#print axioms localization_spectral_edge
#print axioms localizationExcess_le
end Wigner.Oval
