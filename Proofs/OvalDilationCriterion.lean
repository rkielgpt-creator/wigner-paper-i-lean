module
public import OvalLocalizationDilation
public import OvalSegmentSpectral

@[expose] public section

/-! The exponential sufficiency statements at unit Planck scale on actual
dilates, including every positive affine progression of squared radii. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

variable {K : Set ℂ} {R δ ε r : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hr : 0 < r)
    (charts : SegmentJointCharts K r l u G)
    (hf : ∀ t, ∀ y : ℝ, y ∈ Icc (l t) (u t) → 0 < (G t y).re)

include hk hconv hint hc hp hper hr charts hf in
/-- The unit-scale Wigner integral on T • K and the upper spectral excess.
The constants and the threshold are independent of the wave and the dilation. -/
theorem oval_segment_dilates :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      (∀ f : WaveSpace, (∫ z in T • K, wignerLp 1 f f z).re ≤
        (1 + A * exp (-c*T^2)) * ‖f‖^2) ∧
      (∀ z ∈ spectrum ℂ (localization (h := 1) zero_lt_one (hk.smul T)),
        z.im = 0 ∧ z.re ≤ 1 + A * exp (-c*T^2)) ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul T) ≤ A * exp (-c*T^2) := by
  obtain ⟨ρ,A,c,h₀,_,hA,hc',hh₀,he⟩ :=
    oval_segment_spectral hk hconv hint hc hp hper hr charts hf
  refine ⟨A,c,hA,hc',?_⟩
  have ht : Tendsto (fun T : ℝ => (T^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  filter_upwards [ht.eventually (gt_mem_nhds hh₀), eventually_gt_atTop 0] with T hs hT
  obtain ⟨hq,hz,hx⟩ := he (T^2)⁻¹ (by positivity) hs.le
  rw [localization_dilation_spectrum hT hk, localization_dilation_excess hT hk,
    show -c*T^2 = -c/(T^2)⁻¹ from (div_inv_eq_mul _ _).symm]
  refine ⟨?_,hz,hx⟩
  intro f
  rw [← localization_inner (h := 1) zero_lt_one (hk.smul T), ← localization_dilation_inner hT hk,
    localization_inner]
  have hq' := hq (waveDilation hT f)
  rw [LinearIsometryEquiv.norm_map] at hq'
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4)
    (integral_nonneg fun _ => sq_nonneg _))).trans hq'

/-- Restrict any large-dilation excess estimate to an arbitrary affine progression
in squared radius. This step uses only the unit-scale statement. -/
theorem localizationExcess_progression {A c a : ℝ} (hA : 0 < A) (hc : 0 < c)
    (he : ∀ᶠ T : ℝ in atTop,
      localizationExcess (h := 1) zero_lt_one (hk.smul T) ≤ A * exp (-c*T^2))
    (ha : 0 < a) (b : ℝ) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, 0 < a*n+b ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul (√(a*n+b))) ≤ B * exp (-d*n) := by
  refine ⟨A * exp (-c*b),c*a,by positivity,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hs : Tendsto (fun n : ℕ => √(a*n+b)) atTop atTop := Real.tendsto_sqrt_atTop.comp ht
  filter_upwards [hs.eventually he, ht.eventually (eventually_gt_atTop 0)] with n hn hp
  refine ⟨hp,hn.trans_eq ?_⟩
  rw [Real.sq_sqrt hp.le,mul_assoc,← Real.exp_add]
  congr 2
  ring

include hk hconv hint hc hp hper hr charts hf in
theorem oval_segment_dilates_progression {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, 0 < a*n+b ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul (√(a*n+b))) ≤ B * exp (-d*n) := by
  obtain ⟨A,c,hA,hc',he⟩ := oval_segment_dilates hk hconv hint hc hp hper hr charts hf
  exact localizationExcess_progression hk hA hc' (he.mono fun _ h => h.2.2) ha b

#print axioms oval_segment_dilates
#print axioms localizationExcess_progression
#print axioms oval_segment_dilates_progression
end Wigner.Oval
