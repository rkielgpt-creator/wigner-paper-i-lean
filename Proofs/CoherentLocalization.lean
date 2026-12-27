module
public import CoherentPeriod

@[expose] public section

/-! The physical coherent cutoff and the operator comparison in bp:globalerror. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter
open scoped ComplexConjugate

variable {h : ℝ} (hh : 0 < h)

theorem mask_measurable {S : Set ℂ} (hS : MeasurableSet S) :
    Measurable (S.indicator (fun _ => (1:ℂ))) :=
  measurable_const.indicator hS

theorem mask_bound (S : Set ℂ) (z : ℂ) :
    ‖S.indicator (fun _ => (1:ℂ)) z‖ ≤ 1 := by
  by_cases hz : z ∈ S <;> simp [hz]

/-- Coherent compression of multiplication by the indicator of a physical region. -/
def coherentCut {S : Set ℂ} (hS : MeasurableSet S) : WaveSpace →L[ℂ] WaveSpace :=
  coherentToeplitz hh (mask_measurable hS) (mask_bound S)

theorem coherentCut_norm {S : Set ℂ} (hS : MeasurableSet S) :
    ‖coherentCut hh hS‖ ≤ 1 := coherentToeplitz_norm hh _ _

theorem coherentCut_inner {S : Set ℂ} (hS : MeasurableSet S) (f g : WaveSpace) :
    inner ℂ g (coherentCut hh hS f) =
      ∫ z in S, coherentV hh f z * conj (coherentV hh g z) ∂coherentMeasure h := by
  rw [coherentCut, coherentToeplitz_inner, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [hz]

theorem coherentCut_compl {S : Set ℂ} (hS : MeasurableSet S) :
    coherentCut hh hS + coherentCut hh hS.compl = ContinuousLinearMap.id ℂ WaveSpace := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  change inner ℂ g (coherentCut hh hS f + coherentCut hh hS.compl f) = inner ℂ g f
  simp only [inner_add_right, coherentCut_inner]
  have hi : Integrable (fun z => coherentV hh f z * conj (coherentV hh g z)) (coherentMeasure h) :=
    (coherentV_cross_integrable hh f g).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_compl hS hi]
  exact coherentV_parseval hh f g

theorem coherentCut_sq {S : Set ℂ} (hS : MeasurableSet S) (f : WaveSpace) :
    ‖coherentCut hh hS f‖^2 ≤ ∫ z in S, ‖coherentV hh f z‖^2 ∂coherentMeasure h := by
  let V := (coherentAnalysis hh).toContinuousLinearMap
  let a := coherentMultiplier (mask_measurable hS) (mask_bound S) (coherentAnalysis hh f)
  have ha : ‖V.adjoint a‖ ≤ ‖a‖ := by
    simpa only [one_mul] using V.adjoint.le_of_opNorm_le (c := 1)
      (by rw [LinearIsometryEquiv.norm_map]; exact (coherentAnalysis hh).norm_toContinuousLinearMap_le) a
  change ‖V.adjoint a‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq ?_
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_indicator hS]
  have hi : Integrable (fun z => inner ℂ (a z) (a z)) (coherentMeasure h) :=
    L2.integrable_inner a a
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards [coherentMultiplier_ae (mask_measurable hS) (mask_bound S)
    (coherentAnalysis hh f), coherentAnalysis_ae hh f] with z hz hf
  change (inner ℂ (a z) (a z)).re = _
  rw [show a z = S.indicator (fun _ => (1:ℂ)) z * coherentV hh f z from hz.trans (by rw [hf])]
  let v : ℂ := S.indicator (fun _ => (1:ℂ)) z * coherentV hh f z
  change RCLike.re (inner ℂ v v) = _
  rw [← @norm_sq_eq_re_inner ℂ]
  by_cases hs : z ∈ S <;> simp [v, hs]

theorem coherentCut_mul_bound {S : Set ℂ} (hS : MeasurableSet S)
    (hfin : coherentMeasure h S < ⊤) {E : WaveSpace →L[ℂ] WaveSpace}
    (hE : IsSelfAdjoint E) {e : ℝ} (he : 0 ≤ e)
    (hcol : ∀ z ∈ S, ‖E (coherentState hh z)‖ ≤ e) :
    ‖(coherentCut hh hS).comp E‖ ≤ e * √((coherentMeasure h).real S) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ContinuousLinearMap.comp_apply]
  have hs := coherentCut_sq hh hS (E f)
  have hpt (z : ℂ) (hz : z ∈ S) :
      ‖coherentV hh (E f) z‖ ^ 2 ≤ (e * ‖f‖)^2 := by
    change ‖inner ℂ (coherentState hh z) (E f)‖ ^ 2 ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left, hE.adjoint_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hcol z hz) (norm_nonneg _))) 2
  have hmono :
      (∫ z in S, ‖coherentV hh (E f) z‖^2 ∂coherentMeasure h) ≤
      (∫ _ in S, (e * ‖f‖)^2 ∂coherentMeasure h) := by
    apply setIntegral_mono_on
    · have hi := (coherentV_memLp hh (E f)).integrable_norm_rpow (by norm_num) (by norm_num)
      exact Integrable.integrableOn (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pow_two] using hi)
    · exact integrableOn_const hfin.ne
    · exact hS
    · exact hpt
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hmono
  have hr : 0 ≤ (coherentMeasure h).real S := measureReal_nonneg
  have hsq : (e * √((coherentMeasure h).real S) * ‖f‖)^2 =
      (coherentMeasure h).real S * (e * ‖f‖)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr, mul_pow]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hs.trans (hmono.trans_eq hsq.symm))

theorem coherentCut_adjoint {S : Set ℂ} (hS : MeasurableSet S) :
    (coherentCut hh hS).adjoint = coherentCut hh hS := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (𝕜 := ℂ) (coherentCut hh hS g) f,
    coherentCut_inner, coherentCut_inner, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_mul, starRingEnd_apply, star_star, mul_comm]

/-- The adjoint of the left-compressed self-adjoint error gives the
right-compressed error, with the same physical column bound. -/
theorem coherentCut_mul_bound_right {S : Set ℂ} (hS : MeasurableSet S)
    (hfin : coherentMeasure h S < ⊤) {E : WaveSpace →L[ℂ] WaveSpace}
    (hE : IsSelfAdjoint E) {e : ℝ} (he : 0 ≤ e)
    (hcol : ∀ z ∈ S, ‖E (coherentState hh z)‖ ≤ e) :
    ‖E.comp (coherentCut hh hS)‖ ≤ e * √((coherentMeasure h).real S) := by
  have h := coherentCut_mul_bound hh hS hfin hE he hcol
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint] at h
  simpa only [ContinuousLinearMap.adjoint_comp, coherentCut_adjoint hh hS, hE.adjoint_eq] using h

/-- Localized quadratic-form estimate for a self-adjoint error, using the
exact coherent synthesis cutoff, its complementary mass, and a uniform
bound on columns based in the interior set. -/
theorem coherent_localized_error {S : Set ℂ} (hS : MeasurableSet S)
    (hfin : coherentMeasure h S < ⊤) {E : WaveSpace →L[ℂ] WaveSpace}
    (hE : IsSelfAdjoint E) {e δ : ℝ} (he : 0 ≤ e) (hδ : ‖E‖ ≤ δ)
    (hcol : ∀ z ∈ S, ‖E (coherentState hh z)‖ ≤ e) (f : WaveSpace) :
    -(δ * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h)) -
      2 * (e * √((coherentMeasure h).real S)) * ‖f‖^2 ≤ (inner ℂ f (E f)).re := by
  let P := coherentCut hh hS
  let Q := coherentCut hh hS.compl
  let m := e * √((coherentMeasure h).real S)
  have hP : P.adjoint = P := coherentCut_adjoint hh hS
  have hQ : Q.adjoint = Q := by
    have hQ' : Q = ContinuousLinearMap.id ℂ WaveSpace - P :=
      eq_sub_of_add_eq (add_comm P Q ▸ coherentCut_compl hh hS)
    rw [hQ', map_sub, hP, ContinuousLinearMap.adjoint_id]
  have hsum (u : WaveSpace) : P u + Q u = u :=
    DFunLike.congr_fun (coherentCut_compl hh hS) u
  have hPQ : E f = Q (E (Q f)) + E (P f) + P (E (Q f)) := by
    calc
      E f = E (P f) + E (Q f) := by rw [← map_add, hsum]
      _ = E (P f) + (P (E (Q f)) + Q (E (Q f))) := by rw [hsum]
      _ = _ := by abel
  have ha : ‖E (P f)‖ ≤ m * ‖f‖ :=
    (E.comp P).le_of_opNorm_le (coherentCut_mul_bound_right hh hS hfin hE he hcol) f
  have hQf : ‖Q f‖ ≤ ‖f‖ := by
    simpa only [one_mul] using Q.le_of_opNorm_le (coherentCut_norm hh hS.compl) f
  have hb : ‖P (E (Q f))‖ ≤ m * ‖f‖ :=
    ((P.comp E).le_of_opNorm_le (coherentCut_mul_bound hh hS hfin hE he hcol) (Q f)).trans
      (mul_le_mul_of_nonneg_left hQf (by positivity))
  have hi (v : WaveSpace) : -(‖f‖ * ‖v‖) ≤ (inner ℂ f v).re :=
    (neg_le_neg (norm_inner_le_norm _ _)).trans ((neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _))
  have hda := (neg_le_neg (mul_le_mul_of_nonneg_left ha (norm_nonneg f))).trans (hi _)
  have hdb := (neg_le_neg (mul_le_mul_of_nonneg_left hb (norm_nonneg f))).trans (hi _)
  have hmain : -(δ * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h)) ≤
      (inner ℂ f (Q (E (Q f)))).re := by
    rw [← hQ, ContinuousLinearMap.adjoint_inner_right, hQ]
    have he' := (norm_inner_le_norm (𝕜 := ℂ) (Q f) (E (Q f))).trans
      (mul_le_mul_of_nonneg_left (E.le_of_opNorm_le hδ (Q f)) (norm_nonneg _))
    have ht := mul_le_mul_of_nonneg_left (coherentCut_sq hh hS.compl f)
      ((norm_nonneg E).trans hδ)
    have hr : -‖inner ℂ (Q f) (E (Q f))‖ ≤ (inner ℂ (Q f) (E (Q f))).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
    linarith only [hr, he', ht, show ‖Q f‖ * (δ * ‖Q f‖) = δ * ‖Q f‖^2 by ring]
  rw [hPQ, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  change -(δ * _) - 2 * m * ‖f‖^2 ≤ _
  linarith only [hmain, hda, hdb, show ‖f‖ * (m * ‖f‖) = m * ‖f‖^2 by ring]

#print axioms coherentCut_compl
#print axioms coherentCut_sq
#print axioms coherentCut_mul_bound
#print axioms coherentCut_mul_bound_right
#print axioms coherent_localized_error
end Wigner.Fock
