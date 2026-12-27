module
public import ExteriorRadonLocal
public import CoherentPeriod

@[expose] public section

/-! The continuation step in bp:collarzero under the direction-local projection charts. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory MeasureTheory.Measure Set Filter Topology Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ} {R δ ε ρ : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}

theorem ovalGamma_segment_mean_ae_inside
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hχ : χ 0 = 1) :
    ∀ᵐ z : ℂ, z ∈ K → (meanRidge (ovalFamilyGamma K l u G χ) z).re = 0 := by
  have hw (t : ℝ) : l t < u t := by
    obtain ⟨_, _, h⟩ := hc t
    exact h.order
  filter_upwards [segmentResponse_radon_ae hk hc hp, ovalDensity_angular_ae hk hp hw hχ G]
    with z hz he hK
  rw [meanRidge_re_period _ _ (ovalGamma_projected_periodic hp (fun t => (hw t).le) hper z)]
  rw [indicator_of_notMem (not_not_intro hK)] at hz
  convert hz using 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with t ht _
  have ha : ovalFamilyAlpha K l u G χ (t, lineProjection t z) = 0 :=
    ovalAlpha_inside (hp t) (hp t ▸ mem_image_of_mem _ hK)
  simpa only [ha, zero_add] using ht

theorem ovalGamma_segment_collar_zero
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hχ : χ 0 = 1) (hρ : 0 < ρ)
    (hana : AnalyticOnNhd ℝ
      (fun z => (meanRidge (ovalFamilyGamma K l u G χ) z).re)
      (Metric.thickening (2*ρ) K)) :
    ∀ z, Metric.infDist z K < 2*ρ → (meanRidge (ovalFamilyGamma K l u G χ) z).re = 0 := by
  let b := fun z => (meanRidge (ovalFamilyGamma K l u G χ) z).re
  have hs : K ⊆ Metric.thickening (2*ρ) K :=
    Metric.self_subset_thickening (show 0 < 2*ρ by positivity) K
  have hsub : interior K ⊆ Metric.thickening (2*ρ) K := interior_subset.trans hs
  have hz : b =ᵐ[volume.restrict (interior K)] (fun _ => (0:ℝ)) := by
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    filter_upwards [ovalGamma_segment_mean_ae_inside hk hc hp hper hχ] with z hz hzi
    exact hz (interior_subset hzi)
  have heq : EqOn b (fun _ => (0:ℝ)) (interior K) :=
    eqOn_open_of_ae_eq hz isOpen_interior (hana.continuousOn.mono hsub) continuousOn_const
  obtain ⟨z₀,hz₀⟩ := hint
  have hEv : b =ᶠ[𝓝 z₀] (fun _ => (0:ℝ)) :=
    mem_of_superset (isOpen_interior.mem_nhds hz₀) heq
  have hall := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (hconv.thickening (2*ρ)).isPreconnected (hsub hz₀) hEv
  intro z hz
  exact hall ((Metric.mem_thickening_iff_infDist_lt ⟨z₀,interior_subset hz₀⟩).mpr hz)

#print axioms ovalGamma_segment_mean_ae_inside
#print axioms ovalGamma_segment_collar_zero
end Wigner.Oval
