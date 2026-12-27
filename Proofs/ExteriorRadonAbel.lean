module
public import ExteriorRadonJoint

@[expose] public section

/-! Abel inversion against compact plane tests. The normalization uses one
half for the double cover and the full angular measure 2π. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior FourierTransform
open scoped SchwartzMap ContDiff

variable {K : Set ℂ} {R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
  {φ : ℂ → ℂ}

/-- Abel inversion for the physical chord, written on the same full turn
as the exterior density. -/
theorem abel_chord_full_turn (hk : IsCompact K) (hφ : Continuous φ)
    (hi : Integrable φ) (hf : Integrable (𝓕 φ)) :
    Tendsto (fun s => (2 : ℂ)⁻¹ * ∫ t in Ioc 0 (2*π),
      (2 * (π:ℂ))⁻¹ * ∫ q, chordRamp s K t q * radonSlice φ t q)
      (𝓝[>] 0) (𝓝 (∫ z in K, φ z)) := by
  let a := K.indicator fun _ => (1:ℂ)
  have ha : Integrable a :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have h := abel_backprojection ha hφ hi hf
  have hK : (∫ z, a z * φ z) = ∫ z in K, φ z := by
    simp_rw [a, ← Set.indicator_mul_left, one_mul]
    exact integral_indicator hk.measurableSet
  rw [hK] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  let A := fun t => abelLine s (radonSlice a t) (radonSlice φ t)
  have hper : Function.Periodic A (2*π) := by
    intro t
    have he (b : ℂ → ℂ) : radonSlice b (t+2*π) = radonSlice b t := by
      funext x
      simp only [radonSlice, ray, (periodic_circleMap 0 1) t]
    simp only [A, he]
  have ht := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)] at ht
  change (2:ℂ)⁻¹ * (∫ t in Ioo (-π) π, A t) = _
  rw [ht]
  have he (t : ℝ) : A t = (2 * (π:ℂ))⁻¹ * ∫ q, chordRamp s K t q * radonSlice φ t q :=
    abelLine_convolution hs (radonSlice_integrable ha t) (radonSlice_integrable hi t)
  simp_rw [he]

/-- The angle and quadrature are integrated before taking the Abel limit.
The projected test has both the uniform supremum bound and the uniform
mass bound needed to dominate the line pairings. -/
theorem lineResponse_abel_pair (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    let A := fun s t => ∫ q, (1 - (2:ℂ)⁻¹ * chordRamp s K t q) * radonSlice φ t q
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IntegrableOn (A s) (Ioc 0 (2*π))) ∧
    Tendsto (fun s => ∫ t in Ioc 0 (2*π), A s t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc 0 (2*π), ∫ q,
        lineResponse K t (l t) (u t) (G t) q * radonSlice φ t q)) := by
  intro A
  obtain ⟨_,_,h₀⟩ := hc 0
  have hR := h₀.radius
  have hd := h₀.width
  have hε := h₀.error
  have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hsupp
  obtain ⟨M,hM⟩ := hsupp.exists_bound_of_continuous hφ
  obtain ⟨T,hT⟩ := hsupp.isCompact.isBounded.exists_norm_le
  obtain ⟨B,hB,hP⟩ := bounded_radonSlice_family hi hM
    (fun z hz => hT z (subset_tsupport φ hz))
  let C := rampFarBound R δ ε * (∫ z, ‖φ z‖) + B * rampNearBound R δ ε
  have hC : IntegrableOn (fun _ => C) (Ioc 0 (2*π)) := integrableOn_const
  have hm (s : ℝ) : StronglyMeasurable (A s) :=
    StronglyMeasurable.integral_prod_right (f := fun t q =>
      (1 - (2:ℂ)⁻¹ * chordRamp s K t q) * radonSlice φ t q)
      ((stronglyMeasurable_const.sub (stronglyMeasurable_const.mul
        (measurable_chordRamp_joint hk.measurableSet s))).mul
        (measurable_radon_joint hφ.stronglyMeasurable))
  have hb (s : ℝ) (hs : s ∈ Ioc 0 δ) (t : ℝ) : ‖A s t‖ ≤ C := by
    obtain ⟨_,_,h⟩ := hc t
    obtain ⟨hi',hu,hb⟩ := hP t
    have hu' := (h.test_bound hs hi' hB (fun q _ => hb q)).2
    exact (norm_integral_le_integral_norm _).trans
      (hu'.trans (add_le_add (mul_le_mul_of_nonneg_left hu hfar) le_rfl))
  constructor
  · filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    exact Integrable.mono' hC (hm s).aestronglyMeasurable (Eventually.of_forall (hb s hs))
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun s => (hm s).aestronglyMeasurable) ?_ hC ?_
  · filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    exact Eventually.of_forall (hb s hs)
  · filter_upwards with t
    obtain ⟨_,_,h⟩ := hc t
    exact h.whole_chordRamp hk (hp t).subset (hP t).1 hB (fun q _ => (hP t).2.2 q)

#print axioms abel_chord_full_turn
#print axioms lineResponse_abel_pair

/-- Inversion for the physical line response on all compact smooth plane tests. -/
theorem lineResponse_full_turn (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (2 * (π:ℂ))⁻¹ * (∫ t in Ioc 0 (2*π), ∫ q,
      lineResponse K t (l t) (u t) (G t) q * radonSlice φ t q) = ∫ z in Kᶜ, φ z := by
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hsupp
  have hf : Integrable (𝓕 φ) := by
    let ψ := hsupp.toSchwartzMap hφ
    change Integrable (𝓕 (ψ : ℂ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 ψ).integrable
  have hL := abel_chord_full_turn hk hφ.continuous hi hf
  let a := K.indicator fun _ => (1:ℂ)
  have ha : Integrable a :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  let A := fun s t => ∫ q, (1 - (2:ℂ)⁻¹ * chordRamp s K t q) * radonSlice φ t q
  let I := ∫ z, φ z
  have hsum : (∫ z in Kᶜ, φ z) = I - ∫ z in K, φ z :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (integral_add_compl hk.measurableSet hi))
  rw [hsum]
  obtain ⟨hevent,hlim⟩ := lineResponse_abel_pair hk hc hp hφ.continuous hsupp
  refine tendsto_nhds_unique (hlim.const_mul ((2 * (π:ℂ))⁻¹)) ?_
  apply (tendsto_const_nhds.sub hL).congr'
  filter_upwards [self_mem_nhdsWithin, hevent] with s hs hA
  have hI : IntegrableOn (fun _ : ℝ => I) (Ioc 0 (2*π)) := integrableOn_const
  have he (t : ℝ) : (2:ℂ)⁻¹ * ((2 * (π:ℂ))⁻¹ *
      ∫ q, chordRamp s K t q * radonSlice φ t q) = (2 * (π:ℂ))⁻¹ * (I - A s t) := by
    have hi' : Integrable (fun q => chordRamp s K t q * radonSlice φ t q) :=
      (abelLine_convolution_integrable hs (radonSlice_integrable ha t)
        (radonSlice_integrable hi t)).2.2.2
    have hiP := radonSlice_integrable hi t
    have he' : A s t = I - (2:ℂ)⁻¹ * ∫ q, chordRamp s K t q * radonSlice φ t q := by
      simp only [A, sub_mul, one_mul, mul_assoc]
      rw [integral_sub hiP (hi'.const_mul _), integral_const_mul, integral_radonSlice hi]
    rw [he']
    ring
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul, integral_sub hI hA, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (by positivity : 0 ≤ 2*π), Complex.real_smul]
  have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  push_cast
  field_simp
  ring

#print axioms lineResponse_full_turn
end Wigner.Fock
