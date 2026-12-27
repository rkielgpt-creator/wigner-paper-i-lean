module
public import OvalNearDiskRippleBody

@[expose] public section

/-! Optimality in the canonical planar theorem bp:local. Every putative
larger exponent fails even on centrally symmetric strictly convex bodies
with a strict spectral gap at every positive dilation. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Real Filter Topology Metric Wigner.Fock Wigner.Strip.Interior Wigner.Oval.Ripple
open scoped Pointwise

/-- Arbitrarily small examples with an entire periodic radius bounded on
each fixed finite strip. The last clause excludes every analytic extension
of every radial description, even if periodicity is dropped. -/
theorem near_disk_optimality {b α δ₀ : ℝ} (hb : 0 < b) (hα : 1 - b/critical < α)
    (D : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ ∃ K : Set ℂ, ∃ hK : IsCompact K,
      StrictConvex ℝ K ∧ Convex ℝ K ∧ (∀ z ∈ K, -z ∈ K) ∧
      closedBall 0 1 ⊆ K ∧ K ⊆ closedBall 0 (1+δ) ∧
      (∀ R : ℝ, 0 < R →
        sSup (spectrum ℝ (localization (h := 1) zero_lt_one (hK.smul R))) < 1 ∧
        localizationExcess (h := 1) zero_lt_one (hK.smul R) = 0) ∧
      (∃ (r : ℝ → ℝ) (f : ℂ → ℂ), HasRadialMask K r ∧
        Function.Periodic f (2 * (π : ℂ)) ∧ (∀ z, AnalyticAt ℂ f z) ∧
        (∀ t : ℝ, f t = ↑(r t)) ∧
        IsLeast (range r) 1 ∧ IsGreatest (range r) (1+δ) ∧
        ∀ s : ℝ, 0 < s → ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ M) ∧
      ∀ (r : ℝ → ℝ) (f : ℂ → ℂ), HasRadialMask K r →
        AnalyticOnNhd ℂ f {z | |z.im| < b} → (∀ t : ℝ, f t = ↑(r t)) →
        ∃ z : ℂ, |z.im| < b ∧ D * δ ^ α < ‖f z - 1‖ := by
  have hc : 0 < critical := half_pos (log_pos (by norm_num))
  obtain ⟨a,hca,hex⟩ := choose_rate hc hα
  have ha := hc.trans hca
  obtain ⟨d,hd,hgap⟩ := eventual_gap hca
  have hlarge := (ratio_tendsto_atTop ha hb hex).eventually (eventually_gt_atTop D)
  have hsmall := (thickness_tendsto_zero ha).eventually_lt_const hδ₀
  have heven : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun n => show n ≤ 2*n by omega) tendsto_id
  obtain ⟨n,hk,hs,hl,hsc,hconv,hK,hR⟩ :=
    (heven.eventually ((eventually_gt_atTop (0:ℕ)).and
      (hsmall.and (hlarge.and hgap)))).exists
  have hδ := thickness_pos ha hk
  obtain ⟨hi,ho⟩ := disk_bounds ha hk
  refine ⟨thickness a (2*n), hδ, hs, body a (2*n), hK, hsc, hconv,
    even_symmetric a n, hi, ho, ?_, ?_, ?_⟩
  · intro R hpos
    exact ⟨(hR R hpos).1.trans_lt (sub_lt_self _ (hd R hpos)),(hR R hpos).2⟩
  · obtain ⟨hmin,hmax⟩ := radius_extrema ha hk
    exact ⟨_,_,mask ha hk,radius_periodic a _,radius_analytic a _,
      fun t => (mask_trace ha hk (mask ha hk) t).symm,hmin,hmax,
      fun s _ => ⟨stripSize a s _,fun _ hz => radius_bound ha hk hz.le⟩⟩
  · intro r f hm hf ht
    have he := extension_eqOn ha hk hb hm hf ht
    have hlt := (lt_div_iff₀ (rpow_pos_of_pos hδ α)).mp hl
    by_contra! hbound
    apply hlt.not_ge
    apply (strip_isLUB ha hk hb).2
    rintro _ ⟨z,hz,rfl⟩
    dsimp only
    rw [← he hz]
    exact hbound z hz

#print axioms near_disk_optimality

end Wigner.Oval.BoundaryQuotient
