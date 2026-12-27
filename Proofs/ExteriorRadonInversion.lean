module
public import ExteriorRadonAbel

@[expose] public section

/-! Almost-everywhere Radon inversion for the unsplit physical response. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior
open scoped ContDiff

variable {K : Set ℂ} {R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
  {φ : ℂ → ℂ}

section
variable (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
include hk hc hp

/-- The absolute response is integrable in angle and position over a turn
and any compact plane set, including sets crossing the boundary. -/
theorem lineResponse_compact_integrable {S : Set ℂ} (hS : IsCompact S) :
    Integrable (fun p : ℝ × ℂ =>
      lineResponse K p.1 (l p.1) (u p.1) (G p.1) (lineProjection p.1 p.2))
      ((volume.restrict (Ioc 0 (2*π))).prod (volume.restrict S)) := by
  let χ := S.indicator fun _ => (1:ℂ)
  obtain ⟨T,hT⟩ := hS.isBounded.exists_norm_le
  have hi : Integrable χ :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hm : Measurable χ := measurable_const.indicator hS.measurableSet
  have hχ (z : ℂ) : ‖χ z‖ ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [χ,hz]
  have hs (z : ℂ) (hz : χ z ≠ 0) : ‖z‖ ≤ T :=
    hT z (by_contra fun h => hz (indicator_of_notMem h _))
  have hI := lineResponse_joint_integrable hk hc hp hi hm hχ hs
  let μ := volume.restrict (Ioc 0 (2*π))
  have he : μ.prod (volume.restrict S) = (μ.prod volume).restrict (univ ×ˢ S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  apply (integrable_indicator_iff (MeasurableSet.univ.prod hS.measurableSet)).mp
  apply hI.congr
  filter_upwards with p
  by_cases hz : p.2 ∈ S <;> simp [χ,hz]

theorem lineResponse_angular_integrable_ae :
    ∀ᵐ z : ℂ, IntegrableOn
      (fun t => lineResponse K t (l t) (u t) (G t) (lineProjection t z)) (Ioc 0 (2*π)) := by
  have h (n : ℕ) := (ae_restrict_iff' (isCompact_closedBall (0:ℂ) n).measurableSet).mp
    (lineResponse_compact_integrable hk hc hp (isCompact_closedBall 0 n)).prod_left_ae
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
  exact hz n (Metric.mem_closedBall.mpr hn.le)

/-- The normalization is that of the angular mean in the collar split. -/
def lineResponseMean (K : Set ℂ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * (π:ℂ))⁻¹ * (∫ t in Ioc 0 (2*π),
    lineResponse K t (l t) (u t) (G t) (lineProjection t z))

theorem lineResponseMean_locallyIntegrable :
    LocallyIntegrable (lineResponseMean K l u G) volume := by
  apply locallyIntegrable_iff.mpr
  intro S hS
  exact (lineResponse_compact_integrable hk hc hp hS).integral_prod_right.const_mul _

/-- Interchange the angle and position in the Abel inversion after passing
to the physical response on each line. -/
theorem lineResponseMean_pair (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ z, lineResponseMean K l u G z * φ z) = ∫ z in Kᶜ, φ z := by
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hsupp
  obtain ⟨M,hM⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨T,hT⟩ := hsupp.isCompact.isBounded.exists_norm_le
  have hb (z : ℂ) (hz : φ z ≠ 0) := hT z (subset_tsupport φ hz)
  have hI := lineResponse_joint_integrable hk hc hp hi hφ.continuous.measurable hM hb
  obtain ⟨_,hpair⟩ := lineResponse_projected_family hk hc hp hi hφ.continuous.measurable hM hb
  let F := fun t z => lineResponse K t (l t) (u t) (G t) (lineProjection t z) * φ z
  have hswap := integral_integral_swap (f := F) hI
  simp only [F, integral_mul_const] at hswap
  rw [← lineResponse_full_turn hk hc hp hφ hsupp]
  simp only [lineResponseMean, mul_assoc, integral_const_mul]
  rw [← hswap]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact (hpair t).2.2

#print axioms lineResponse_compact_integrable
#print axioms lineResponse_angular_integrable_ae
#print axioms lineResponseMean_locallyIntegrable
#print axioms lineResponseMean_pair

/-- Unsplit complex identity on the whole plane. -/
theorem lineResponseMean_eq_indicator_ae :
    lineResponseMean K l u G =ᵐ[volume] (Kᶜ.indicator fun _ => (1:ℂ)) := by
  apply ae_eq_of_integral_contDiff_smul_eq (lineResponseMean_locallyIntegrable hk hc hp)
    ((locallyIntegrable_const _).indicator hk.measurableSet.compl)
  intro f hf hfs
  let ψ : ℂ → ℂ := fun z => (f z : ℂ)
  have hd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hf
  have hs : HasCompactSupport ψ := hfs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have he (z : ℂ) : f z • lineResponseMean K l u G z = lineResponseMean K l u G z * ψ z := by
    rw [Complex.real_smul, mul_comm]
  simp_rw [he, lineResponseMean_pair hk hc hp hd hs]
  rw [← integral_indicator hk.measurableSet.compl]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Kᶜ <;> simp [h, Complex.real_smul, ψ]

/-- Real angular identity in the interval convention used by the exterior
charge. The same null set covers interior and exterior points. -/
theorem lineResponse_radon_ae :
    ∀ᵐ z : ℂ,
      (∫ t in (0:ℝ)..2*π, (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re) /
        (2*π) = Kᶜ.indicator (fun _ => (1 : ℝ)) z := by
  filter_upwards [lineResponseMean_eq_indicator_ae hk hc hp,
    lineResponse_angular_integrable_ae hk hc hp] with z hz hi
  let f := fun t => lineResponse K t (l t) (u t) (G t) (lineProjection t z)
  have hr : (∫ t in Ioc 0 (2*π), (f t).re) = (∫ t in Ioc 0 (2*π), f t).re :=
    integral_re hi
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π), hr, div_eq_inv_mul]
  have he : (lineResponseMean K l u G z).re =
      (2*π)⁻¹ * (∫ t in Ioc 0 (2*π), f t).re := by
    rw [← Complex.re_ofReal_mul]
    push_cast
    rfl
  rw [← he, hz]
  by_cases h : z ∈ Kᶜ <;> simp [h]

/-- Drop-in discharge of the Radon premise of `ovalDensity_uniform_charge`,
simultaneously valid for any positive separation. -/
theorem lineResponse_radon_exterior_ae {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re) /
        (2*π) = 1 := by
  filter_upwards [lineResponse_radon_ae hk hc hp] with z hz hd
  have hout : z ∈ Kᶜ := fun h => (hρ.trans_le hd).ne' (Metric.infDist_zero_of_mem h)
  rw [hz, indicator_of_mem hout]

#print axioms lineResponseMean_eq_indicator_ae
#print axioms lineResponse_radon_ae
#print axioms lineResponse_radon_exterior_ae
end
end Wigner.Fock
