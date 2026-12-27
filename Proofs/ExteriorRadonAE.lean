module
public import ExteriorDensity
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

/-! Absolute estimates and plane pairing for the Abel limit.
The line filters use common RampChart radii and error. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior FourierTransform
open scoped SchwartzMap

variable {K V W : Set ℂ} {R δ ε a b t : ℝ} {g : ℂ → ℂ}
  {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}

/-- Absolute test estimate for the limit, with the same constants as for positive heights. -/
theorem lineResponse_test_bound (hc : RampChart R δ ε V W K t a b g) (hk : IsCompact K)
    (hp : lineProjection t '' K ⊆ Icc a b)
    {P : ℝ → ℂ} (hi : Integrable P) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖P x‖ ≤ B) :
    Integrable (fun x => lineResponse K t a b g x * P x) ∧
    (∫ x, ‖lineResponse K t a b g x * P x‖) ≤
      rampFarBound R δ ε * (∫ x, ‖P x‖) + B * rampNearBound R δ ε := by
  let C := rampFarBound R δ ε * (∫ x, ‖P x‖) + B * rampNearBound R δ ε
  let F := fun s x => (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * P x
  let L := fun x => lineResponse K t a b g x * P x
  have hm (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul
      (((measurable_chordRamp_joint hk.measurableSet s).comp_measurable
         (measurable_const.prodMk measurable_id)).aestronglyMeasurable))).mul
       hi.aestronglyMeasurable
  have ht : ∀ᵐ x, Tendsto (fun s => F s x) (𝓝[>] 0) (𝓝 (L x)) := by
    filter_upwards [hc.ae_lineResponse hk hp] with x hx using hx.mul tendsto_const_nhds
  have hC (s : ℝ) (hs : s ∈ Ioc 0 δ) : Integrable (F s) ∧ (∫ x, ‖F s x‖) ≤ C :=
    hc.test_bound hs hi hB (fun x _ => hb x)
  have hu : (∫⁻ x, ‖L x‖ₑ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun s => ‖F s x‖ₑ) (𝓝[>] 0) := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx using hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun s => ∫⁻ x, ‖F s x‖ₑ) (𝓝[>] 0) :=
        lintegral_liminf_le' (fun s => (hm s).aemeasurable.eNorm)
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le'
        apply Eventually.frequently
        filter_upwards [Ioc_mem_nhdsGT hc.width] with s hs
        obtain ⟨hi', hu'⟩ := hC s hs
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hi']
        exact ENNReal.ofReal_le_ofReal hu'
  have hL : Integrable L :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ hm ht, hu.trans_lt ENNReal.ofReal_lt_top⟩
  have hc₀ : 0 ≤ C :=
    (integral_nonneg (fun _ => norm_nonneg _)).trans (hC δ ⟨hc.width, le_rfl⟩).2
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hL, ENNReal.ofReal_le_ofReal_iff hc₀] at hu
  exact ⟨hL, hu⟩

theorem compact_radonSlice_bound {φ : ℂ → ℂ} {T M : ℝ} (hM : ∀ z, ‖φ z‖ ≤ M)
    (hT : ∀ z, φ z ≠ 0 → ‖z‖ ≤ T) (t q : ℝ) :
    ‖radonSlice φ t q‖ ≤ ∫ p : ℝ, (Icc (-T) T).indicator (fun _ => M) p := by
  have hi : Integrable ((Icc (-T) T).indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr integrableOn_const
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall ?_)
  intro p
  by_cases hp : p ∈ Icc (-T) T
  · rw [indicator_of_mem hp]
    exact hM _
  · rw [indicator_of_notMem hp]
    by_cases he : φ (ray t q p) = 0
    · simp [he]
    exfalso
    apply hp
    have hn : |p| ≤ ‖ray t q p‖ := by
      simpa [ray, coordinate] using Complex.abs_im_le_norm (coordinate q p)
    exact abs_le.mp (hn.trans (hT _ he))

def absTest (φ : ℂ → ℂ) (z : ℂ) : ℂ := ‖φ z‖

theorem norm_radon_abs (φ : ℂ → ℂ) (t q : ℝ) :
    ‖radonSlice (absTest φ) t q‖ = ∫ p, ‖φ (ray t q p)‖ := by
  unfold radonSlice absTest
  rw [integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

theorem projected_abs_pair (t : ℝ) {b : ℝ → ℂ} {φ : ℂ → ℂ} (hφ : Integrable φ)
    (hb : Measurable b) (hm : Measurable φ)
    (hi : Integrable (fun q => b q * radonSlice (absTest φ) t q)) :
    Integrable (fun z => b (lineProjection t z) * φ z) ∧
    (∫ z, ‖b (lineProjection t z) * φ z‖) = (∫ q, ‖b q * radonSlice (absTest φ) t q‖) ∧
    (∫ z, b (lineProjection t z) * φ z) = ∫ q, b q * radonSlice φ t q := by
  have he (q : ℝ) : (∫ p, ‖b q * φ (ray t q p)‖) = ‖b q * radonSlice (absTest φ) t q‖ := by
    simp only [norm_mul, norm_radon_abs, integral_const_mul]
  let F := fun p : ℝ × ℝ => b p.1 * φ (ray t p.1 p.2)
  have hf : Measurable F := (hb.comp measurable_fst).mul
    (hm.comp (by unfold ray coordinate; fun_prop))
  have hF : Integrable F (volume.prod volume) := by
    rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
      Measure.volume_eq_prod] at hφ
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hφ.prod_right_ae] with q hq
      simpa only [F, Function.comp_apply, planeChart_apply] using hq.const_mul (b q)
    · simp only [F, he]
      exact hi.norm
  constructor
  · rw [← (planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding,
      Measure.volume_eq_prod]
    simpa only [Function.comp_def, planeChart_apply, lineProjection_ray] using hF
  constructor
  · rw [← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
      Measure.volume_eq_prod]
    simp only [planeChart_apply, lineProjection_ray]
    exact (integral_prod _ hF.norm).trans (integral_congr_ae (Eventually.of_forall he))
  · rw [← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
      Measure.volume_eq_prod]
    simp only [planeChart_apply, lineProjection_ray]
    exact (integral_prod _ hF).trans (by simp only [F, radonSlice, integral_const_mul])

#print axioms lineResponse_test_bound
#print axioms compact_radonSlice_bound
#print axioms norm_radon_abs
#print axioms projected_abs_pair
end Wigner.Fock
