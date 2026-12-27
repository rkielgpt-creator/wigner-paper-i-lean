module
public import ExteriorRadonAE

@[expose] public section

/-! Local absolute integrability of the physical response, jointly in the
angle and the plane variable. At every height we use the actual line filter.
The chart family need not be measurably selected. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior

variable {K : Set ℂ} {R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}
  {φ : ℂ → ℂ} {T M : ℝ}

/-- The two endpoint graphs are measurable. On the open projection the Abel
limit is pointwise, so the exterior representative can be retained on the
entire complement, including both endpoints. -/
theorem lineResponse_joint_measurable (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t)) :
    Measurable (fun p : ℝ × ℝ => lineResponse K p.1 (l p.1) (u p.1) (G p.1) p.2) := by
  have hw (t : ℝ) : l t ≤ u t := by
    obtain ⟨_, _, h⟩ := hc t
    exact h.order.le
  have hproj : Continuous (Function.uncurry lineProjection) := by
    unfold Function.uncurry lineProjection
    fun_prop
  have hl : Continuous l := by
    have he : l = fun t => sInf (lineProjection t '' K) := by
      funext t
      rw [hp, csInf_Icc (hw t)]
    rw [he]
    exact hk.continuous_sInf hproj
  have hu : Continuous u := by
    have he : u = fun t => sSup (lineProjection t '' K) := by
      funext t
      rw [hp, csSup_Icc (hw t)]
    rw [he]
    exact hk.continuous_sSup hproj
  let F := fun (s : ℝ) (p : ℝ × ℝ) =>
    if p.2 ∈ Ioo (l p.1) (u p.1) then 1 - (2 : ℂ)⁻¹ * chordRamp s K p.1 p.2
    else (exteriorBeta K p.1 p.2 : ℂ)
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (l p.1) (u p.1)} :=
    (measurableSet_lt (hl.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.measurable.comp measurable_fst))
  have hm (s : ℝ) : StronglyMeasurable (F s) :=
    (Measurable.ite hs (measurable_const.sub (measurable_const.mul
      (measurable_chordRamp_joint hk.measurableSet s).measurable))
      (exteriorBeta_measurable hk.measurableSet).complex_ofReal).stronglyMeasurable
  refine (stronglyMeasurable_of_tendsto (𝓝[>] (0 : ℝ)) hm ?_).measurable
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨_, _, h⟩ := hc p.1
  by_cases hx : p.2 ∈ Ioo (l p.1) (u p.1)
  · simp only [F, lineResponse, ite_eq_left hx]
    exact interior_chordRamp_limit h.convex h.opened (h.analytic.mono h.sub)
      (h.mem_segment (left_mem_Icc.mpr h.order.le))
      (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.real h.chord hx
  · simp only [F, lineResponse, ite_eq_right hx]
    exact tendsto_const_nhds

/-- Uniform bounds for the projected tests, allowing compact indicators as
well as smooth functions. -/
theorem bounded_radonSlice_family (hi : Integrable φ)
    (hM : ∀ z, ‖φ z‖ ≤ M) (hT : ∀ z, φ z ≠ 0 → ‖z‖ ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, Integrable (radonSlice φ t) ∧
      (∫ q, ‖radonSlice φ t q‖) ≤ (∫ z, ‖φ z‖) ∧ ∀ q, ‖radonSlice φ t q‖ ≤ B := by
  have hb := compact_radonSlice_bound hM hT
  refine ⟨_, (norm_nonneg _).trans (hb 0 0), fun t => ⟨radonSlice_integrable hi t, ?_, hb t⟩⟩
  have ht := hi.norm
  rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod] at ht
  rw [← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod, integral_prod (fun p => ‖φ (planeChart t p)‖) ht]
  apply integral_mono (radonSlice_integrable hi t).norm ht.integral_prod_left
  intro q
  simp only [Function.comp_apply, planeChart_apply]
  exact norm_integral_le_integral_norm _

#print axioms lineResponse_joint_measurable
#print axioms bounded_radonSlice_family

/-- Before averaging in the angle, bound the *absolute* plane integral by
a constant uniform in direction. The second identity pairs the actual line
representative against the projected test. -/
theorem lineResponse_projected_family (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hi : Integrable φ) (hm : Measurable φ)
    (hM : ∀ z, ‖φ z‖ ≤ M) (hT : ∀ z, φ z ≠ 0 → ‖z‖ ≤ T) :
    ∃ C : ℝ, ∀ t : ℝ,
      let b := lineResponse K t (l t) (u t) (G t)
      Integrable (fun z => b (lineProjection t z) * φ z) ∧
      (∫ z, ‖b (lineProjection t z) * φ z‖) ≤ C ∧
      (∫ z, b (lineProjection t z) * φ z) = ∫ q, b q * radonSlice φ t q := by
  have ha : Integrable (absTest φ) := hi.norm.ofReal
  have he (z : ℂ) : ‖absTest φ z‖ = ‖φ z‖ := Complex.norm_of_nonneg (norm_nonneg _)
  obtain ⟨B,hB,hP⟩ := bounded_radonSlice_family ha (fun z => (he z).trans_le (hM z))
    (fun z hz => hT z (fun h => hz (by simp [absTest, h])))
  refine ⟨rampFarBound R δ ε * (∫ z, ‖absTest φ z‖) + B * rampNearBound R δ ε, ?_⟩
  intro t b
  obtain ⟨_, _, h⟩ := hc t
  obtain ⟨hiP, huP, hbP⟩ := hP t
  obtain ⟨hi',hu'⟩ := lineResponse_test_bound h hk (hp t).subset hiP hB hbP
  have hb : Measurable b := (lineResponse_joint_measurable hk hc hp).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hI,heI,hpair⟩ := projected_abs_pair t hi hb hm hi'
  have hR := h.radius
  have hd := h.width
  have hε := h.error
  have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
  exact ⟨hI, heI.trans_le (hu'.trans (add_le_add (mul_le_mul_of_nonneg_left huP hfar)
    le_rfl)), hpair⟩

/-- Fubini applies on a full turn to the unsplit response with any bounded
measurable plane test of bounded support. -/
theorem lineResponse_joint_integrable (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hi : Integrable φ) (hm : Measurable φ)
    (hM : ∀ z, ‖φ z‖ ≤ M) (hT : ∀ z, φ z ≠ 0 → ‖z‖ ≤ T) :
    Integrable (fun p : ℝ × ℂ =>
      lineResponse K p.1 (l p.1) (u p.1) (G p.1) (lineProjection p.1 p.2) * φ p.2)
      ((volume.restrict (Ioc 0 (2*π))).prod volume) := by
  let F := fun t z => lineResponse K t (l t) (u t) (G t) (lineProjection t z) * φ z
  have hproj : Continuous (fun p : ℝ × ℂ => (p.1, lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hf : StronglyMeasurable (Function.uncurry F) :=
    (((lineResponse_joint_measurable hk hc hp).comp hproj.measurable).mul
      (hm.comp measurable_snd)).stronglyMeasurable
  obtain ⟨C,hC⟩ := lineResponse_projected_family hk hc hp hi hm hM hT
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun t => (hC t).1), ?_⟩
  have hμ : IntegrableOn (fun _ => C) (Ioc 0 (2*π)) := integrableOn_const
  have hmass : StronglyMeasurable (fun t => ∫ z, ‖F t z‖) :=
    StronglyMeasurable.integral_prod_right (f := fun t z => ‖F t z‖) hf.norm
  refine Integrable.mono' hμ hmass.aestronglyMeasurable (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (hC t).2.1

#print axioms lineResponse_projected_family
#print axioms lineResponse_joint_integrable
end Wigner.Fock
