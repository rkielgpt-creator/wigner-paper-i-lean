module
public import ExteriorRadonShift

@[expose] public section

/-! Uniform Abel estimates on direction-dependent projection segments. Only
the collar thickness, the upper half-width and the size bound are common. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior Metric

variable {K V W : Set ℂ} {R δ ε a b t : ℝ} {g : ℂ → ℂ}

theorem rampBounds_mono_radius {r : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hd : 0 < δ) (he : 0 ≤ ε) :
    rampFarBound r δ ε ≤ rampFarBound R δ ε ∧
    rampNearBound r δ ε ≤ rampNearBound R δ ε := by
  have hR' := hr.trans_le hR
  have hM : rampFactorBound r δ ε ≤ rampFactorBound R δ ε := by
    unfold rampFactorBound
    gcongr
  have hM₀ : 0 ≤ rampFactorBound r δ ε := by unfold rampFactorBound; positivity
  have hM₁ := hM₀.trans hM
  constructor
  · unfold rampFarBound
    gcongr
  · unfold rampNearBound
    dsimp only
    gcongr

namespace SegmentRampChart
variable (h : SegmentRampChart R δ ε V W K t a b g)
include h

theorem radius : 0 < R := (half_pos (sub_pos.mpr h.order)).trans_le h.halfWidth

theorem mem_segment {y : ℝ} (hy : y ∈ Icc a b) : (y : ℂ) ∈ V := by
  have hd := h.width
  exact h.inner _ hy (mem_closedBall_self (by positivity))

theorem sub : V ⊆ W := fun z hz => h.outer z hz (mem_closedBall_self h.width.le)

theorem ae_lineResponse (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b) :
    ∀ᵐ x : ℝ, Tendsto (fun s => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x)
      (𝓝[>] 0) (𝓝 (lineResponse K t a b g x)) := by
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hna, hnb] with x hxa hxb
  unfold lineResponse
  split_ifs with hx
  · exact interior_chordRamp_limit h.convex h.opened (h.analytic.mono h.sub)
      (h.mem_segment (left_mem_Icc.mpr h.order.le))
      (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.real h.chord hx
  · exact exterior_chord hk fun hy =>
      hx ⟨lt_of_le_of_ne (hp.subset hy).1 hxa.symm, lt_of_le_of_ne (hp.subset hy).2 hxb⟩

#print axioms ae_lineResponse

theorem response_recenter (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b) :
    let c := (a+b)/2
    let τ := fun z : ℂ => z + (c:ℂ)
    lineResponse (shiftAlongNormal K t c) t (a-c) (b-c) (g ∘ τ) =ᵐ[volume]
      (fun x => lineResponse K t a b g (x+c)) := by
  intro c τ
  have hl := h.recenter.ae_lineResponse (shiftAlongNormal_compact hk t c)
    (shiftAlongNormal_projection hp c).subset
  have hr := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae
    (h.ae_lineResponse hk hp)
  filter_upwards [hl,hr] with x hx hy
  simp_rw [chordRamp_shiftAlongNormal] at hx
  exact tendsto_nhds_unique hx hy

theorem test_bound {s : ℝ} (hs : s ∈ Ioc 0 δ) {P : ℝ → ℂ} (hi : Integrable P)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖P x‖ ≤ B) :
    Integrable (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x) ∧
    (∫ x, ‖(1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x‖) ≤
      rampFarBound R δ ε * (∫ x, ‖P x‖) + B * rampNearBound R δ ε := by
  let c := (a+b)/2
  have hm := measurePreserving_add_right volume c
  have hi' : Integrable (fun x => P (x+c)) := hm.integrable_comp_of_integrable hi
  obtain ⟨hi'',hu⟩ := h.recenter.test_bound hs hi' hB (fun x _ => hb _)
  simp only [chordRamp_shiftAlongNormal] at hi'' hu
  let F := fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x
  have he : Integrable F :=
    (hm.integrable_comp_emb (MeasurableEquiv.addRight c).measurableEmbedding).mp hi''
  refine ⟨he, ?_⟩
  rw [integral_add_right_eq_self (fun x => ‖F x‖) c,
    integral_add_right_eq_self (fun x => ‖P x‖) c] at hu
  obtain ⟨h₁,h₂⟩ := rampBounds_mono_radius (half_pos (sub_pos.mpr h.order))
    h.halfWidth h.width h.error
  exact hu.trans (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (integral_nonneg fun _ => norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ hB))

#print axioms response_recenter
#print axioms test_bound

theorem response_test_bound (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b)
    {P : ℝ → ℂ} (hi : Integrable P) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖P x‖ ≤ B) :
    Integrable (fun x => lineResponse K t a b g x * P x) ∧
    (∫ x, ‖lineResponse K t a b g x * P x‖) ≤
      rampFarBound R δ ε * (∫ x, ‖P x‖) + B * rampNearBound R δ ε := by
  let c := (a+b)/2
  have hm := measurePreserving_add_right volume c
  have hi' : Integrable (fun x => P (x+c)) := hm.integrable_comp_of_integrable hi
  obtain ⟨hi'',hu⟩ := lineResponse_test_bound h.recenter (shiftAlongNormal_compact hk t c)
    (shiftAlongNormal_projection hp c).subset hi' hB (fun x => hb _)
  let F := fun x => lineResponse K t a b g x * P x
  have he := (h.response_recenter hk hp).mul (EventuallyEq.rfl (f := fun x => P (x+c)))
  have hiF : Integrable (fun x => F (x+c)) := hi''.congr he
  refine ⟨(hm.integrable_comp_emb (MeasurableEquiv.addRight c).measurableEmbedding).mp hiF, ?_⟩
  have hn := integral_congr_ae (he.fun_comp Norm.norm)
  simp only [Function.comp_apply, Pi.mul_apply] at hn
  rw [← integral_add_right_eq_self (fun x => ‖F x‖) c]
  apply le_trans hn.ge
  rw [integral_add_right_eq_self (fun x => ‖P x‖) c] at hu
  obtain ⟨h₁,h₂⟩ := rampBounds_mono_radius (half_pos (sub_pos.mpr h.order))
    h.halfWidth h.width h.error
  exact hu.trans (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (integral_nonneg fun _ => norm_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ hB))

/-- Return to the original coordinates after the Abel limit on the translated
line. Neither the test nor the physical response in the conclusion is shifted. -/
theorem whole_chordRamp (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b)
    {P : ℝ → ℂ} (hi : Integrable P) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖P x‖ ≤ B) :
    Tendsto (fun s => ∫ x : ℝ, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, lineResponse K t a b g x * P x)) := by
  let c := (a+b)/2
  have hi' : Integrable (fun x => P (x+c)) :=
    (measurePreserving_add_right volume c).integrable_comp_of_integrable hi
  have ht := h.recenter.whole_chordRamp (shiftAlongNormal_compact hk t c)
    (shiftAlongNormal_projection hp c).subset hi' hB (fun x _ => hb _)
  have he := (h.response_recenter hk hp).mul (EventuallyEq.rfl (f := fun x => P (x+c)))
  have he' := integral_congr_ae he
  simp only [Pi.mul_apply] at he'
  rw [← integral_add_right_eq_self (fun x => lineResponse K t a b g x * P x) c, ← he']
  apply ht.congr'
  filter_upwards with s
  simp_rw [chordRamp_shiftAlongNormal]
  exact integral_add_right_eq_self (fun x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x) c

#print axioms response_test_bound
#print axioms whole_chordRamp
end SegmentRampChart
end Wigner.Fock
