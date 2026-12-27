module
public import AngularChord

@[expose] public section

/-!
Absolute integrability of the limiting physical response. Fatou's lemma
preserves the regularized L¹ bound on every line. A measurable Radon
representative also gives angular measurability of the absolute line mass
without a measurable choice of charts or endpoints.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

variable {R δ ε t a b : ℝ} {V W K : Set ℂ} {g : ℂ → ℂ} {h : ℝ}

private def regular (h : ℝ) (f k : 𝓢(ℝ, ℂ)) (K : Set ℂ) (s t x : ℝ) : ℂ :=
  (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) *
    radonSlice (wignerLp h (f.toLp 2) (k.toLp 2)) t x

private theorem regular_measurable (hk : IsCompact K) (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) (s : ℝ) :
    StronglyMeasurable (fun y : ℝ × ℝ => regular h f k K s y.1 y.2) :=
  (stronglyMeasurable_const.sub (stronglyMeasurable_const.mul
    (measurable_chordRamp_joint hk.measurableSet s))).mul
    (measurable_radon_joint (wignerLp_continuous hh _ _).stronglyMeasurable)

private theorem regular_tendsto (hc : RampChart R δ ε V W K t a b g) (hk : IsCompact K)
    (hp : lineProjection t '' K ⊆ Icc a b) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    ∀ᵐ x : ℝ, Tendsto (fun s => regular h f k K s t x) (𝓝[>] 0)
      (𝓝 (lineResponse K t a b g x * rotatedProduct hh t f k x)) := by
  have he : radonSlice (wignerLp h (f.toLp 2) (k.toLp 2)) t =ᵐ[volume]
      rotatedProduct hh t f k := rotated_marginal hh t f k
  filter_upwards [hc.ae_lineResponse hk hp, he] with x hx heq
  rw [← heq]
  exact hx.mul tendsto_const_nhds

/-- One constant bounds all limiting absolute line masses with the given
collars and error, even when the body varies. -/
theorem physical_response_family (R δ ε : ℝ) (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, ∀ {V W K : Set ℂ} {t a b : ℝ} {g : ℂ → ℂ},
      RampChart R δ ε V W K t a b g → IsCompact K → lineProjection t '' K ⊆ Icc a b →
      Integrable (fun x => lineResponse K t a b g x * rotatedProduct hh t f k x) ∧
      (∫ x, ‖lineResponse K t a b g x * rotatedProduct hh t f k x‖) ≤ C := by
  obtain ⟨C, hC⟩ := rotated_chordRamp_family R δ ε hh f k
  refine ⟨C, ?_⟩
  intro V W K t a b g hc hk hp
  let F := fun s => regular h f k K s t
  let L := fun x => lineResponse K t a b g x * rotatedProduct hh t f k x
  have hm (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    ((regular_measurable hk hh f k s).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have ht : ∀ᵐ x, Tendsto (fun s => F s x) (𝓝[>] 0) (𝓝 (L x)) :=
    regular_tendsto hc hk hp hh f k
  have he : radonSlice (wignerLp h (f.toLp 2) (k.toLp 2)) t =ᵐ[volume]
      rotatedProduct hh t f k := rotated_marginal hh t f k
  have hb : (∫⁻ x, ‖L x‖ₑ) ≤ ENNReal.ofReal C := by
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
        obtain ⟨hi, hu⟩ := hC hc s hs
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hu)
        rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
        apply lintegral_congr_ae
        filter_upwards [he] with x hx
        exact congrArg (fun z => ‖(1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * z‖ₑ) hx
  have hi : Integrable L :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ hm ht, hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hC₀ : 0 ≤ C :=
    (integral_nonneg (fun _ => norm_nonneg _)).trans (hC hc δ ⟨hc.width, le_rfl⟩).2
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.ofReal_le_ofReal_iff hC₀] at hb
  exact ⟨hi, hb⟩

theorem physical_line_integrable (hc : RampChart R δ ε V W K t a b g) (hk : IsCompact K)
    (hp : lineProjection t '' K ⊆ Icc a b) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => lineResponse K t a b g x * rotatedProduct hh t f k x) := by
  obtain ⟨_, hC⟩ := physical_response_family R δ ε hh f k
  exact (hC hc hk hp).1

#print axioms physical_response_family
#print axioms physical_line_integrable

section Angles
variable {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

theorem angular_response_integrable
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun t => ∫ x, lineResponse K t (a t) (b t) (g t) x *
      rotatedProduct hh t f k x) (Ioo (-π) π) := by
  let L := fun t => ∫ x, lineResponse K t (a t) (b t) (g t) x * rotatedProduct hh t f k x
  have ht : Tendsto (fun s => chordPair s K hh f k) (𝓝[>] 0) (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro t
    obtain ⟨_, _, hct⟩ := hc t
    exact physical_line_limit hct hk (hp t) hh f k
  have hm : StronglyMeasurable L := stronglyMeasurable_of_tendsto _
    (fun s => measurable_chord_pair hk.measurableSet hh f k s) ht
  obtain ⟨C, hC⟩ := physical_response_family R δ ε hh f k
  have hi : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  refine Integrable.mono' hi hm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro t
  obtain ⟨_, _, hct⟩ := hc t
  exact (norm_integral_le_integral_norm _).trans (hC hct hk (hp t)).2

/-- Absolute mass is measurable and integrable before the line pairing
can have any cancellation. The sequence in the proof is independent of
direction and of the geometric charts. -/
theorem angular_response_norm_integrable
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun t => ∫ x, ‖lineResponse K t (a t) (b t) (g t) x *
      rotatedProduct hh t f k x‖) (Ioo (-π) π) := by
  obtain ⟨C, hC⟩ := physical_response_family R δ ε hh f k
  obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  let P := fun t x => lineResponse K t (a t) (b t) (g t) x * rotatedProduct hh t f k x
  let F := fun (n : ℕ) (y : ℝ × ℝ) => ‖regular h f k K (s n) y.1 y.2‖ₑ
  let M := fun t x => liminf (fun n => F n (t, x)) atTop
  have hF (n : ℕ) : Measurable (F n) := (regular_measurable hk hh f k (s n)).measurable.eNorm
  have hM : Measurable (fun t => ∫⁻ x, M t x) :=
    Measurable.lintegral_prod_right (f := M) (Measurable.liminf hF)
  have he (t : ℝ) : (∫ x, ‖P t x‖) = (∫⁻ x, M t x).toReal := by
    obtain ⟨_, _, hct⟩ := hc t
    have hi : Integrable (P t) := (hC hct hk (hp t)).1
    rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [regular_tendsto hct hk (hp t) hh f k] with x hx
    exact (hx.comp hs).eNorm.liminf_eq.symm
  have hm : Measurable (fun t => ∫ x, ‖P t x‖) := by
    simp_rw [he]
    exact hM.ennreal_toReal
  have hi : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  refine Integrable.mono' hi hm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro t
  obtain ⟨_, _, hct⟩ := hc t
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (hC hct hk (hp t)).2

#print axioms angular_response_integrable
#print axioms angular_response_norm_integrable
end Angles
end Wigner.Strip.Interior
