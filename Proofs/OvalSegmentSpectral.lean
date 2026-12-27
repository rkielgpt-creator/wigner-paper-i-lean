module
public import OvalSegmentForm
public import OvalSegmentUniform
public import OvalSpectrum

@[expose] public section

/-! The sufficiency estimate in the semiclassical normalization h = R⁻².
Both the Wigner form and the spectral excess are for the actual localization. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ} {R δ ε r : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hr : 0 < r)
    (charts : SegmentJointCharts K r l u G)
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → 0 < (G t y).re)

include hk hconv hint hc hp hper hr charts hf in
/-- The physical Wigner form and spectrum at every sufficiently small h.
All collar, cutoff and comparison data are derived. The factor on the closed
projection is only assumed pointwise positive. -/
theorem oval_segment_spectral :
    ∃ ρ A c h₀ : ℝ, 0 < ρ ∧ 0 < A ∧ 0 < c ∧ 0 < h₀ ∧
    ∀ h : ℝ, ∀ hh : 0 < h, h ≤ h₀ →
      (∀ f : WaveSpace, (∫ z in K, wignerLp h f f z).re +
        1/4 * (∫ z in {z | infDist z K ≤ ρ}ᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) ≤
        (1 + A * exp (-c/h)) * ‖f‖^2) ∧
      (∀ z ∈ spectrum ℂ (localization hh hk), z.im = 0 ∧ z.re ≤ 1 + A * exp (-c/h)) ∧
      localizationExcess hh hk ≤ A * exp (-c/h) := by
  have ho (t : ℝ) : l t < u t := by
    obtain ⟨_,_,ht⟩ := hc t
    exact ht.order
  obtain ⟨D,hD,hw⟩ := oval_projection_width hk hp ho
  obtain ⟨m,hm,hg⟩ := charts.uniform_positive hk (hint.mono interior_subset) hr.le hp hper hf
  obtain ⟨ρ,A,c,h₀,hρ,hA,hc',hh₀,he⟩ :=
    oval_segment_form hk hconv hint hc hp hper hr charts hm hD hw hg
  refine ⟨ρ,A,c,h₀,hρ,hA,hc',hh₀,?_⟩
  intro h hh hsmall
  have hb (f : WaveSpace) : (inner ℂ f (localization hh hk f)).re ≤
      (1 + A * exp (-c/h)) * ‖f‖^2 :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4)
      (integral_nonneg fun _ => sq_nonneg _))).trans (he h hh hsmall f)
  refine ⟨?_,fun _ hz => ⟨wave_spectrum_real (localization_selfAdjoint hh hk) hz,
    wave_spectrum_le hb hz⟩,localizationExcess_le hh hk (by positivity) hb⟩
  intro f
  rw [← localization_inner hh hk]
  exact he h hh hsmall f

include hk hconv hint hc hp hper hr charts hf in
/-- The exponential upper edge at inverse-square scales. -/
theorem oval_segment_large_radius :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ hT : 0 < T,
      localizationExcess (h := (T^2)⁻¹) (by positivity) hk ≤ A * exp (-c*T^2) := by
  obtain ⟨_,A,c,h₀,_,hA,hc',hh₀,he⟩ :=
    oval_segment_spectral hk hconv hint hc hp hper hr charts hf
  refine ⟨A,c,hA,hc',?_⟩
  have ht : Tendsto (fun T : ℝ => (T^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  filter_upwards [ht.eventually (gt_mem_nhds hh₀)] with T hT hpos
  exact (he (T^2)⁻¹ (by positivity) hT.le).2.2.trans_eq (by rw [div_inv_eq_mul])

include hk hconv hint hc hp hper hr charts hf in
/-- In particular the same conclusion holds on every positive affine progression
in squared radius, with the constant shift absorbed into the prefactor. -/
theorem oval_segment_progression {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < a*n+b,
      localizationExcess (h := (a*n+b)⁻¹) (by positivity) hk ≤ A * exp (-c*n) := by
  obtain ⟨_,A,c,h₀,_,hA,hc',hh₀,he⟩ :=
    oval_segment_spectral hk hconv hint hc hp hper hr charts hf
  refine ⟨A * exp (-c*b),c*a,by positivity,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => (a*n+b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop b
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha))
  filter_upwards [ht.eventually (gt_mem_nhds hh₀)] with n hn hpos
  refine (he (a*n+b)⁻¹ (by positivity) hn.le).2.2.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, div_inv_eq_mul]
  congr 2
  ring

#print axioms oval_segment_spectral
#print axioms oval_segment_large_radius
#print axioms oval_segment_progression
end Wigner.Oval
