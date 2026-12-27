module
public import StripExampleWigner
public import WalkEndpointRay

@[expose] public section

/-!
# Spectral statements for the angular strip

Article Theorem 5.1(ii) and Corollary 5.2 in physical coordinates.
We use the trial state of PhysicalEndpoint directly at h = 1/k and combine
the two spectral estimates with a common choice of radius and prefactor.
-/
noncomputable section
namespace Wigner.Strip
open Set Filter Topology Real MeasureTheory Wigner.Fock Wigner.Strip.Interior
open Wigner.Strip.Endpoint

private theorem spectrum_above_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {f : H} (hv : (inner ℂ f f).re < (inner ℂ f (A f)).re) :
    ∃ s ∈ spectrum ℝ A, 1 < s := by
  by_contra! hb
  have hle : A ≤ algebraMap ℝ (H →L[ℂ] H) 1 := (le_algebraMap_iff_spectrum_le ha).mpr hb
  rw [map_one] at hle
  have h := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f (f - A f)).re at h
  rw [inner_sub_right, Complex.sub_re, sub_nonneg] at h
  exact hv.not_ge h

theorem strip_spectral_examples {s ε : ℝ} (hs : s ≤ log 2 / 2) (he : 0 < ε) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ Even k ∧ Differentiable ℂ (radiusExt k) ∧
      Function.Periodic (radiusExt k) (2*(π:ℂ)) ∧
      (∀ t : ℝ, radiusExt k t = (radius k t : ℂ)) ∧
      (∀ z : ℂ, |z.im| ≤ s → ‖radiusExt k z - 1‖ < ε) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      Convex ℝ (shape k) ∧ ∃ (hc : IsCompact (shape k)) (hh : 0 < (k : ℝ)⁻¹),
        1 < sSup (spectrum ℝ (localization hh hc)) := by
  obtain ⟨k,hN,hk,hev,ha,hsym,hcur,hcv,hc,hv⟩ := symmetric_examples hs he N
  have ht : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hh := inv_pos.mpr ht
  refine ⟨k,hN,hev,radiusExt_entire k,radiusExt_periodic k,radiusExt_real k,ha,
    hsym,hcur,hcv,hc,hh,?_⟩
  obtain ⟨f,hf,_,hlt⟩ := hv
  let g : WaveSpace := hf.toLp f
  have hg : ⇑g =ᵐ[volume] f := hf.coeFn_toLp
  have hm : inner ℂ g g = ((∫ x, ‖f x‖^2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hw : (inner ℂ g g).re < (inner ℂ g (localization hh hc g)).re := by
    have hi : IntegrableOn (wignerLp (k : ℝ)⁻¹ g g) (shape k) volume :=
      (wignerLp_continuous hh g g).continuousOn.integrableOn_compact hc
    have hir := integral_re hi
    simp only [RCLike.re_to_complex] at hir
    rw [hm, Complex.ofReal_re, localization_inner, ← hir]
    simp_rw [wignerLp, wigner_ae _ _ _ hg hg]
    exact hlt
  obtain ⟨s,hs,hgt⟩ := spectrum_above_one (localization_selfAdjoint hc hh) hw
  exact hgt.trans_le (le_csSup (spectrum.isCompact _ _).bddAbove hs)

private theorem gap_mono {R S c e h : ℝ} (hR : 0 < R) (hRS : R ≤ S)
    (hc : 0 < c) (hce : c ≤ e) (hh : 0 < h) :
    1/4 * (c * min h 1 * exp (-S^2/h)) ≤
      1/4 * (e * min h 1 * exp (-R^2/h)) := by
  have hr := div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hR.le hRS 2)) hh.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right hce (by positivity)) (exp_le_exp.mpr hr)
    (exp_pos _).le (mul_nonneg (hc.le.trans hce) (by positivity))) (by norm_num)

/-- The two bodies share one spectral gap at every positive Planck scale.
For the shear we use the coordinate pair and for the radial profile the complex plane. -/
theorem strip_examples_spectral_gap :
    ∃ η R c : ℝ, 0 < η ∧ 1 < R ∧ 0 < c ∧
      ∀ δ : ℝ, |δ| < η →
        (δ ≠ 0 → ∀ F : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          Wigner.Shear.oval δ ≠ F '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1}) ∧
        (δ ≠ 0 → ∀ F : ℂ ≃ᵃ[ℝ] ℂ,
          Chord.radialBody (Fourth.radius δ) ≠ F '' Metric.closedBall (0 : ℂ) 1) ∧
        ∀ K : Set ℂ, (K = Shear.shearMask δ ∨ K = Chord.radialBody (Fourth.radius δ)) →
          ∃ hk : IsCompact K, ∀ {h : ℝ} (hh : 0 < h),
            IsSelfAdjoint (localization hh hk) ∧
            (spectrum ℝ (localization hh hk)).Nonempty ∧
            sSup (spectrum ℝ (localization hh hk)) ≤ 1 - c * min h 1 * exp (-R^2/h) := by
  obtain ⟨η,hη,d,_,⟨R,c,hr,hc,hd⟩,hs⟩ := Shear.shear_spectral_gap
  obtain ⟨ε,hε,g,_,⟨S,e,hw,he,hg⟩,hf⟩ := Fourth.fourth_harmonic_gap
  refine ⟨min η ε,max R S,1/4 * min c e,lt_min hη hε,hr.trans_le (le_max_left _ _),
    by positivity,?_⟩
  intro δ hδ
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  obtain ⟨_,_,hns,hsK,hb⟩ := hs δ h₁
  obtain ⟨_,_,_,hnf,hfK,hf'⟩ := hf δ h₂
  refine ⟨hns,hnf,?_⟩
  intro K hK
  rcases hK with rfl | rfl
  · refine ⟨hsK,?_⟩
    intro h hh
    obtain ⟨_,ha,_,hne,hgap⟩ := hb hh
    refine ⟨ha,hne,hgap.trans (sub_le_sub_left ?_ _)⟩
    rw [hd, mul_assoc (1/4 : ℝ), mul_assoc (1/4 : ℝ)]
    exact gap_mono (zero_lt_one.trans hr) (le_max_left _ _)
      (lt_min hc he) (min_le_left _ _) hh
  · refine ⟨hfK,?_⟩
    intro h hh
    obtain ⟨ha,_,hne,hgap⟩ := hf' hh
    refine ⟨ha,hne,hgap.trans (sub_le_sub_left ?_ _)⟩
    rw [hg, mul_assoc (1/4 : ℝ), mul_assoc (1/4 : ℝ)]
    exact gap_mono (zero_lt_one.trans hw) (le_max_right _ _)
      (lt_min hc he) (min_le_right _ _) hh

#print axioms strip_spectral_examples
#print axioms strip_examples_spectral_gap
end Wigner.Strip
