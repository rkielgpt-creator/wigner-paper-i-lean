module
public import AngularDecayTests

@[expose] public section

/-!
Two limits of the same Abel-regularized physical integral. On a small
test ball the continued response gives the cutoff average. Fourier
inversion gives the complement of the mask. Uniform domination is
needed only after testing on each line.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Real Set MeasureTheory Filter Topology Metric Wigner.Fock FourierTransform
open scoped SchwartzMap

variable {K : Set ℂ} {r R δ ε : ℝ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}
  {φ : 𝓢(ℂ, ℂ)}

def abelTest (s : ℝ) (K : Set ℂ) (φ : 𝓢(ℂ, ℂ)) (t : ℝ) : ℂ :=
  ∫ x, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * radonSlice φ t x

private lemma abelTest_measurable (hk : IsCompact K) (s : ℝ) (u : 𝓢(ℂ, ℂ)) :
    StronglyMeasurable (abelTest s K u) := by
  have hP := measurable_radon_joint u.continuous.stronglyMeasurable
  have hA := measurable_chordRamp_joint hk.measurableSet s
  exact StronglyMeasurable.integral_prod_right
    (f := fun t x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * radonSlice u t x)
    ((stronglyMeasurable_const.sub (stronglyMeasurable_const.mul hA)).mul hP)

private lemma abelTest_bound
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hs : tsupport ⇑φ ⊆ ball 0 r) :
    ∃ C : ℝ, ∀ s ∈ Ioc 0 δ, ∀ t : ℝ,
      Integrable (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * radonSlice φ t x) ∧
      ‖abelTest s K φ t‖ ≤ C := by
  obtain ⟨A, B, hB, hP⟩ := test_slice_family hs
  refine ⟨rampFarBound R δ ε * A + B * rampNearBound R δ ε, ?_⟩
  intro s hδ t
  obtain ⟨_, _, ht⟩ := hc t
  obtain ⟨hi, hA, hb⟩ := hP t
  obtain ⟨hI, hbound⟩ := ht.test_bound hδ hi hB (fun x _ => hb x)
  have hr := ht.radius
  have hd := ht.width
  have he := ht.error
  have hf : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
  exact ⟨hI, (norm_integral_le_integral_norm _).trans
    (hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hA hf) le_rfl))⟩

/-- The tested Abel limit inside a ball meeting only the open projections. -/
theorem abelTest_cut_limit (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (hf : ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (a p.1) (b p.1) p.2)
      {p | |p.2| ≤ R})
    (hi : ∀ t, Ioo (-r) r ⊆ Ioo (a t) (b t))
    (hs : tsupport ⇑φ ⊆ ball 0 r) :
    Tendsto (fun s => (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, abelTest s K φ t)
      (𝓝[>] 0) (𝓝 (∫ z, ridgeAverage (cutGamma R a b g) z * φ z)) := by
  have hM (p : ℝ × ℝ) : ‖cutGamma R a b g p‖ ≤ stripError R δ ε := by
    obtain ⟨_, _, ht⟩ := hc p.1
    exact ht.gamma_bound p.2
  rw [ridgeAverage_test (gamma_measurable hf) hM φ.integrable]
  obtain ⟨_, _, h₀⟩ := hc 0
  obtain ⟨C, hC⟩ := abelTest_bound hc hs
  have hconst : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun s => (abelTest_measurable hk s φ).aestronglyMeasurable)
      ?_ hconst (Eventually.of_forall fun t => ?_)
  · filter_upwards [Ioc_mem_nhdsGT h₀.width] with s hs'
    exact Eventually.of_forall fun t => (hC s hs' t).2
  · obtain ⟨_, _, ht⟩ := hc t
    obtain ⟨_, _, hB, hP⟩ := test_slice_family hs
    have htend := ht.whole_chordRamp hk (hp t) (hP t).1 hB (fun x _ => (hP t).2.2 x)
    have he (x : ℝ) : lineResponse K t (a t) (b t) (g t) x * radonSlice φ t x =
        cutGamma R a b g (t, x) * radonSlice φ t x := by
      by_cases hx : x ∈ Ioo (-r) r
      · have hy := hi t hx
        have hz : |x| ≤ R := abs_le.mpr ⟨ht.left.trans hy.1.le, hy.2.le.trans ht.right⟩
        simp only [lineResponse, cutGamma, ite_eq_left hy, ite_eq_left hz]
      · rw [test_slice_zero hs t hx, mul_zero, mul_zero]
    simp_rw [he] at htend
    exact htend

private lemma abelTest_line {s t : ℝ} (hk : IsCompact K) (hs : 0 < s)
    (hi : Integrable (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * radonSlice φ t x)) :
    (2 : ℂ)⁻¹ * abelLine s (chordSlice K t) (radonSlice φ t) =
      (2 * (π : ℂ))⁻¹ * ((∫ z, φ z) - abelTest s K φ t) := by
  have hL : Integrable (chordSlice K t) :=
    radonSlice_integrable ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hk.measure_lt_top.ne)) t
  have hP := radonSlice_integrable φ.integrable t
  rw [abelLine, abelLine_convolution hs hL hP, ← integral_radonSlice φ.integrable t,
    abelTest, ← integral_sub hP hi, mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold chordRamp
  ring

/-- The very same regularization converges to the complement pairing
by the signed polar Fourier inversion identity. -/
theorem abelTest_mask_limit (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hs : tsupport ⇑φ ⊆ ball 0 r) :
    Tendsto (fun s => (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, abelTest s K φ t)
      (𝓝[>] 0) (𝓝 (∫ z in Kᶜ, φ z)) := by
  let u := K.indicator (fun _ => (1 : ℂ))
  have hu : Integrable u := (integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const hk.measure_lt_top.ne)
  have hf : Integrable (𝓕 (φ : ℂ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ).integrable
  have ht := abel_backprojection hu φ.continuous φ.integrable hf
  have he : (∫ z, u z * φ z) = ∫ z in K, φ z := by
    simp_rw [u, ← Set.indicator_mul_left, one_mul]
    exact integral_indicator hk.measurableSet
  have hcompl : (∫ z in Kᶜ, φ z) = (∫ z, φ z) - ∫ z in K, φ z := by
    rw [← integral_add_compl (μ := volume) hk.measurableSet φ.integrable, add_sub_cancel_left]
  rw [he] at ht
  rw [hcompl]
  obtain ⟨_, _, h₀⟩ := hc 0
  obtain ⟨C, hC⟩ := abelTest_bound hc hs
  apply (tendsto_const_nhds.sub ht).congr'
  filter_upwards [Ioc_mem_nhdsGT h₀.width] with s hδ
  have hconst : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  have hA : IntegrableOn (abelTest s K φ) (Ioo (-π) π) :=
    hconst.mono' (abelTest_measurable hk s φ).aestronglyMeasurable
      (Eventually.of_forall fun t => (hC s hδ t).2)
  let I := ∫ z, φ z
  have hI : IntegrableOn (fun _ => I) (Ioo (-π) π) := integrableOn_const
  have hline (t : ℝ) : (2 : ℂ)⁻¹ * abelLine s (radonSlice u t) (radonSlice φ t) =
      (2 * (π : ℂ))⁻¹ * (I - abelTest s K φ t) := abelTest_line hk hδ.1 (hC s hδ t).1
  rw [← integral_const_mul]
  simp_rw [hline]
  rw [integral_const_mul, integral_sub hI hA]
  have hv : (∫ _ : ℝ in Ioo (-π) π, I) = 2 * (π : ℂ) * I := by
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]),
      Complex.real_smul]
    push_cast
    ring
  rw [hv]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  change I - _ = _
  field_simp
  ring

#print axioms abelTest_cut_limit
#print axioms abelTest_mask_limit

end Wigner.Strip.Interior
