module
public import CoherentSegmentGlobal
public import ExteriorSegmentCharge

@[expose] public section

/-! The positive charge and correction on actual waves, integrated against the
physical coherent measure. The angular lower bound only holds almost everywhere. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ} {h ρ M N : ℝ} {j γ : ℝ × ℝ → ℝ}

theorem meanRidge_nonneg (hj : ∀ p, 0 ≤ j p) (z : ℂ) : 0 ≤ (meanRidge j z).re := by
  unfold meanRidge
  rw [integral_complex_ofReal, show (2*(π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (integral_nonneg fun t => hj _)

theorem meanRidge_diagonal_integrable (hh : 0 < h) (hj : Measurable j)
    (hb : ∀ p, |j p| ≤ M) (f : WaveSpace) :
    Integrable (fun z => (meanRidge j z).re * ‖coherentV hh f z‖^2) (coherentMeasure h) := by
  have hi : Integrable (fun z => ‖coherentV hh f z‖^2) (coherentMeasure h) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pow_two] using
      (coherentV_memLp hh f).integrable_norm_rpow (by norm_num) (by norm_num)
  apply hi.bdd_mul (c := M) (Complex.continuous_re.measurable.comp
    (meanRidge_measurable hj)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (meanRidge_bound hb z)

/-- The combined coherent charge dominates half the exterior coherent mass.
The measure-zero exceptional set is passed from planar volume to the scaled measure. -/
theorem coherent_mass_le_charge (hh : 0 < h) (hρ : 0 < ρ) (hj : Measurable j)
    (hb : ∀ p, |j p| ≤ M) (hg : Measurable γ) (hγ : ∀ p, |γ p| ≤ N)
    (hn : ∀ p, 0 ≤ j p) (hz : ∀ z, infDist z K < 2*ρ → (meanRidge γ z).re = 0)
    (he : ∀ᵐ z : ℂ, ρ ≤ infDist z K → (meanRidge j z).re + (meanRidge γ z).re ≥ 1/2)
    (f : WaveSpace) :
    1/2 * (∫ z in {z | infDist z K ≤ ρ}ᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
      (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) +
      (∫ z, (meanRidge γ z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) := by
  let S := {z | infDist z K ≤ ρ}
  have hS : MeasurableSet S := (isClosed_le (continuous_infDist_pt K) continuous_const).measurableSet
  have hi : Integrable (fun z => ‖coherentV hh f z‖^2) (coherentMeasure h) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, pow_two] using
      (coherentV_memLp hh f).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi₁ := meanRidge_diagonal_integrable hh hj hb f
  have hi₂ := meanRidge_diagonal_integrable hh hg hγ f
  have he' : ∀ᵐ z ∂coherentMeasure h, ρ ≤ infDist z K →
      (meanRidge j z).re + (meanRidge γ z).re ≥ 1/2 := Measure.ae_smul_measure he _
  rw [← integral_indicator hS.compl, ← integral_const_mul, ← integral_add hi₁ hi₂]
  apply integral_mono_ae ((hi.indicator hS.compl).const_mul _) (hi₁.add hi₂)
  filter_upwards [he'] with z hez
  rw [Pi.add_apply, ← add_mul]
  by_cases hd : infDist z K ≤ ρ
  · rw [indicator_of_notMem (show z ∉ Sᶜ from not_not.mpr hd), mul_zero,
      hz z (by linarith), add_zero]
    exact mul_nonneg (meanRidge_nonneg hn z) (sq_nonneg _)
  · rw [indicator_of_mem (show z ∈ Sᶜ from hd)]
    exact mul_le_mul_of_nonneg_right (hez (le_of_not_ge hd)) (sq_nonneg _)

variable {R δ ε r m D : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ ψ : ℝ → ℝ}

/-- Use one trim scale in both the exterior angular estimate and the Gaussian
comparison. The scale and both constants are independent of h and of the wave. -/
theorem oval_segment_coherent_charge
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hr : 0 < r) (hrδ : r ≤ δ)
    (charts : SegmentJointCharts K r l u G)
    (hm : 0 < m) (hD : 0 < D) (hw : ∀ t, D ≤ u t - l t)
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → m ≤ (G t y).re)
    (hρ : 0 < ρ) (hsmall : ρ ≤ ovalCollarRadius m D (segmentInteriorBound R δ ε) r)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (hs : ContDiff ℝ 1 χ)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (h1 : ∀ v, 2 ≤ v → ψ v = 1) (hsψ : ContDiff ℝ 1 ψ) :
    let α := ovalFamilyAlpha K l u G χ
    let γ := ovalFamilyGamma K l u G χ
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ h : ℝ, ∀ hh : 0 < h, ∀ f : WaveSpace,
      (∀ θ, Integrable (fun s => α (θ,s) * ‖oscillatorRotation hh θ f s‖^2)) →
      Integrable (lineForm hh α f) (volume.restrict (Ioo (-π) π)) →
      1/2 * (∫ z in {z | infDist z K ≤ ρ}ᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
        (2*π)⁻¹ * (∫ θ in Ioo (-π) π, lineForm hh α f θ) +
        A * exp (-c/h) * ‖f‖^2 +
        (∫ z, (meanRidge γ z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) := by
  intro α γ
  obtain ⟨_,_,h₀⟩ := hc 0
  have hne := hint.mono interior_subset
  have hA := h₀.interiorBound_nonneg
  have h3 : 3*ρ ≤ r := by linarith [(ovalCollarRadius_spec hm hD hA hr).2.1]
  have hF (t y : ℝ) (hy : infDist y (lineProjection t '' K) ≤ r) :
      ‖interiorF (G t) (l t) (u t) y‖ ≤ segmentInteriorBound R δ ε := by
    obtain ⟨_,_,ht⟩ := hc t
    exact ht.interior_bound_of_dist (hp t) (hy.trans hrδ)
  obtain ⟨η,hη,_,_,he⟩ := oval_charge_of_segmentRampCharts hk hne hconv hc hp hm hD hA hr
    hw hf hF (charts.continuousOn_real hk hne) hper hρ hsmall hs.continuous.measurable
    hχ (hone 0 ⟨le_rfl,by positivity⟩) hcut hsψ.continuous.measurable hψ h1
  obtain ⟨d,B,hd,hdη,hB,hBd,hv,hl⟩ := ovalTrimSymbol_scale_of_segmentRampCharts hk hc hp
    hη (by positivity) (h3.trans hrδ) hχ hcut hs hψ hz h1 hsψ
  have hch (t : ℝ) : chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator
      (fun y : ℝ => 2 * (↑(√((y-l t)*(u t-y))) : ℂ) * G t y) := by
    obtain ⟨_,_,ht⟩ := hc t
    exact ht.chord
  have hW (t : ℝ) : D ≤ u t - l t ∧ u t - l t ≤ 2*R := by
    obtain ⟨_,_,ht⟩ := hc t
    exact ⟨hw t, by linarith [ht.halfWidth]⟩
  have hg (t y : ℝ) (hy : y ∈ Icc (l t) (u t)) :
      m ≤ (G t y).re ∧ (G t y).re ≤ ε + 1 := by
    obtain ⟨_,_,ht⟩ := hc t
    have hbound := (Complex.re_le_norm _).trans (ht.close _ (ht.sub (ht.mem_segment hy)))
    rw [Complex.sub_re, Complex.one_re] at hbound
    exact ⟨hf t y hy, sub_le_iff_le_add.mp hbound⟩
  have hM : 0 ≤ ε + 1 := add_nonneg h₀.error zero_le_one
  let M := 1 + segmentInteriorBound R δ ε + (2*(ε+1)*√(2*R)/π)*(√η)⁻¹
  have hbounds := ovalTrimSymbol_bounds hk hp hm hM hD hA hr hW hg hch hF hρ hsmall
    hχ hcut hψ hz hη
  have hγ := ovalGamma_segment_measurable hk hint (charts.mono h3) hcut hs.continuous.measurable
  have hb := ovalGamma_segment_bound hc hp (h3.trans hrδ) hχ hcut
  have hj := ovalTrimSymbol_measurable hk hγ hsψ.continuous.measurable η
  have hjb : ∀ p, |ovalTrimSymbol K l u G χ ψ η p| ≤ M := fun p => (hbounds p).2.2.1
  have hzero := ovalGamma_segment_collar_zero_of_charts hk hconv hint hc hp hper hρ
    (by linarith) (charts.mono (by linarith)) hone
  refine ⟨M*√2,d^2/2,by unfold M; positivity,by positivity,?_⟩
  intro h hh f hi ht
  refine (coherent_mass_le_charge hh hρ hj hjb hγ hb (fun p => (hbounds p).2.1)
    hzero he f).trans (add_le_add_left ?_ _)
  exact exterior_coherent_charge hj hjb hh hd hdη hB hBd hv hl
    (fun p => (hbounds p).2.2.2.1) (fun p => (hbounds p).1)
    (fun p hv' => (hbounds p).2.2.2.2 (hd.trans hv')) f hi ht

#print axioms coherent_mass_le_charge
#print axioms oval_segment_coherent_charge
end Wigner.Oval
