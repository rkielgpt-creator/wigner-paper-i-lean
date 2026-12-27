module
public import InteriorReal
public import RampBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
Fixed-direction interior Abel convergence. The height-independent majorant
is locally integrable even on a neighborhood of the two endpoints. It
yields both L¹ convergence on the projection and the tested integral limit.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b t : ℝ} {K : Set ℂ}

/-- One integrable majorant controls both sides of both endpoints for all
sufficiently small positive regularization parameters in this direction. -/
theorem chordRamp_dominated (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)) :
    ∃ δ > (0 : ℝ), ∃ B : ℝ → ℝ, (∀ l r, IntervalIntegrable B volume l r) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        IntervalIntegrable (fun x => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x) volume (a - δ) (b + δ) ∧
        ∀ᵐ x : ℝ, x ∈ Icc (a - δ) (b + δ) → ‖1 - (2 : ℂ)⁻¹ * chordRamp s K t x‖ ≤ B x := by
  obtain ⟨δ, hd, M, hM, h⟩ := chord_factor_bounds hV ho hg ha hb hab
  let B (x : ℝ) := M + M * M + M * segmentRootMajorant a b x
  have hB (l r : ℝ) : IntervalIntegrable B volume l r :=
    intervalIntegrable_const.add ((intervalIntegrable_segmentRootMajorant a b l r).const_mul M)
  refine ⟨δ, hd, B, hB, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hd] with s hs
  have hp (x : ℝ) (hx : x ∈ Icc (a - δ) (b + δ)) := h x hx s (Ioc_subset_Icc_self hs)
  have hi := intervalIntegrable_normalized_deriv hV ho hg ha hb hab
    (show a - δ ≤ b + δ by linarith) hs.1 (fun x hx => (hp x hx).1)
  have he := chordRamp_eq_normalized hV hg ha hb hab hr hL hs.1
  constructor
  · simp_rw [he]
    rw [intervalIntegrable_iff]
    exact (Complex.ofRealCLM.comp Complex.reCLM).integrable_comp hi.def'
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hna, hnb] with x hxa hxb hx
  obtain ⟨hz,hF,hG,hD,hR⟩ := hp x hx
  have him : 0 < ((x : ℂ) + s * Complex.I).im := by simpa using hs.1
  have hder : ‖deriv (segmentRoot a b) (x + s * Complex.I)‖ ≤ segmentRootMajorant a b x := by
    simpa using norm_deriv_segmentRoot_le hab him (by simpa using hxa) (by simpa using hxb)
  rw [he x, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_normalized_deriv_le hV ho hg ha hb hab hz
    him hF hG hD hR).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hder hM.le)))

#print axioms chordRamp_dominated

private lemma interior_ae (hab : a < b) : ∀ᵐ x : ℝ, x ∈ Ι a b → x ∈ Ioo a b := by
  have hne : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with x hne hx
  rw [uIoc_of_le hab.le] at hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩

private lemma interior_subset {δ : ℝ} (hd : 0 < δ) (hab : a < b) :
    [[a,b]] ⊆ [[a - δ,b + δ]] := by
  rw [uIcc_of_le hab.le, uIcc_of_le (by linarith : a - δ ≤ b + δ)]
  exact Icc_subset_Icc (by linarith) (by linarith)

/-- Strong L¹ convergence on the full projection interval. The limit is
the continued interior value, with no contribution from endpoint atoms. -/
theorem interior_chordRamp_L1 (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)) :
    Tendsto (fun s => ∫ x : ℝ in a..b,
      ‖1 - (2 : ℂ)⁻¹ * chordRamp s K t x - interiorF g a b x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hd, B, hB, h⟩ := chordRamp_dominated hV ho hg ha hb hab hr hL
  have hc : ContinuousOn (interiorF g a b) V :=
    continuousOn_const.sub (halfHilbert_slice hV ho ha hb hg).deriv.continuousOn
  have hi : IntervalIntegrable (fun x : ℝ => interiorF g a b x) volume a b :=
    (hc.comp Complex.continuous_ofReal.continuousOn (real_segment_mem hV ha hb)).intervalIntegrable
  have hsub : Icc a b ⊆ Icc (a - δ) (b + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have ht : Tendsto (fun s => ∫ x : ℝ in a..b,
      ‖1 - (2 : ℂ)⁻¹ * chordRamp s K t x - interiorF g a b x‖) (𝓝[>] 0)
      (𝓝 (∫ _x : ℝ in a..b, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => B x + ‖interiorF g a b x‖) ?_ ?_ ((hB a b).add hi.norm) ?_
    · filter_upwards [h] with s hs
      exact (((hs.1.mono_set (interior_subset hd hab)).sub hi).norm).def'.aestronglyMeasurable
    · filter_upwards [h] with s hs
      filter_upwards [hs.2, interior_ae hab] with x hbound hmem hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add
        (hbound (hsub (Ioo_subset_Icc_self (hmem hx)))) le_rfl)
    · filter_upwards [interior_ae hab] with x hmem hx
      have hx' := interior_chordRamp_limit hV ho hg ha hb hr hL (hmem hx)
      simpa using (hx'.sub (tendsto_const_nhds (x := interiorF g a b x))).norm
  simpa using ht

#print axioms interior_chordRamp_L1

/-- Tested interior Abel convergence in one direction, including both
endpoints of the interval. The test is bounded by compactness. -/
theorem interior_chordRamp_integral (hV : Convex ℝ V) (ho : IsOpen V)
    (hg : AnalyticOnNhd ℂ g V) (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u))
    {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Icc a b)) :
    Tendsto (fun s => ∫ x : ℝ in a..b, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * φ x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ in a..b, interiorF g a b x * φ x)) := by
  obtain ⟨δ, hd, B, hB, h⟩ := chordRamp_dominated hV ho hg ha hb hab hr hL
  have hsub : Icc a b ⊆ Icc (a - δ) (b + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have hc : ContinuousOn φ [[a,b]] := by rw [uIcc_of_le hab.le]; exact hφ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => B x * ‖φ x‖) ?_ ?_ ((hB a b).mul_continuousOn hc.norm) ?_
  · filter_upwards [h] with s hs
    exact ((hs.1.mono_set (interior_subset hd hab)).mul_continuousOn hc).def'.aestronglyMeasurable
  · filter_upwards [h] with s hs
    filter_upwards [hs.2, interior_ae hab] with x hbound hmem hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound (hsub (Ioo_subset_Icc_self (hmem hx)))) (norm_nonneg _)
  · filter_upwards [interior_ae hab] with x hmem hx
    exact (interior_chordRamp_limit hV ho hg ha hb hr hL (hmem hx)).mul tendsto_const_nhds

#print axioms interior_chordRamp_integral

end Wigner.Strip.Interior
