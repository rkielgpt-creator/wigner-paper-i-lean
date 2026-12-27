module
public import OpposingCenterRectangle

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

/-- Include the actual cutoff and spectator weight. On a high dyadic
interval the factor 1/D pays for the sum over intervals. -/
theorem weighted_center_strip {ε σ R L δ u v D C : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσR : σ*R=1) (hL : 0 ≤ L)
    (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    {m : ℝ × ℝ → ℂ} (hm : Measurable m) (hmb : ∀ p, ‖m p‖ ≤ 1)
    (hD : 0 < D) (hDy : ∀ τ ∈ Icc u v, D ≤ 1 + |τ|) (hC : 0 ≤ C)
    (hs : ∀ h : ℝ, |h| ≤ L → ∀ f g : PhysicalH 4, σ * (∫ τ in Icc u v,
       ‖inner ℂ g (globalShearFamily 4 ε hσ (τ,time (shearB ε) σ τ h) f)‖) ≤
        C*(‖f‖^2+‖g‖^2)) :
    ‖∫ p in strip (shearB ε) σ L u v, m p • tubeWeightedAction
      (globalShearFamily 4 ε hσ) ε σ R j χ p‖ ≤
        2*L*(fixedTubeWeightConstant ε 1 1 * D⁻¹ * (2*C)) := by
  let A := tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ
  have hi : Integrable A := weightedPhysicalTube_integrable_four χ hε hσ hσ1 hδ hj hχ hb hz
  have hc : Continuous A := weightedPhysicalTube_continuous 4 hε hσ R j hχ
  have hc' := chart_continuous (shearB ε) σ
  have hi' : IntegrableOn (A ∘ chart (shearB ε) σ) (Icc u v ×ˢ Icc (-L) L) :=
    (hc.comp hc').continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine rectangle_bound hσ hL _ (masked_int hi hm hmb)
    (masked_int hi' (hm.comp hc'.measurable) (fun p => hmb _)) ?_
  intro h hh
  let q := fun τ => chart (shearB ε) σ (τ,h)
  let k := fun p : ℝ × ℝ => m p *
    ((χ (tubeCoordinate ε p) : ℂ) * tubeWeight ε σ p.1 p.2 R j)
  have hq : Continuous q := hc'.comp (continuous_id.prodMk continuous_const)
  have hk : Measurable k := hm.mul ((Complex.continuous_ofReal.comp
    (hχ.comp (tubeCoordinate_continuous ε))).measurable.mul
    (globalTubeWeight_continuous hε hσ R j).measurable)
  have hw := fixedTubeWeightConstant_nonneg ε 1 1
  have hb' (τ : ℝ) (ht : τ ∈ Icc u v) :
      ‖(k ∘ q) τ‖ ≤ fixedTubeWeightConstant ε 1 1 * D⁻¹ := by
    dsimp only [Function.comp_apply,k]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    refine (mul_le_of_le_one_left (mul_nonneg (hb _).1 (norm_nonneg _)) (hmb _)).trans ?_
    by_cases hcond : absoluteTubeCond ε δ (q τ)
    · refine (mul_le_of_le_one_left (norm_nonneg _) (hb _).2).trans ?_
      have hdec := weightedTube_linear_decay (R:=R) hσ hσ1 hδ hj _ hcond
      have hfix : fixedTubeWeightConstant ε σ R = fixedTubeWeightConstant ε 1 1 := by
        unfold fixedTubeWeightConstant; rw [hσR,one_mul]
      rw [hfix] at hdec
      have hinv : (1+|τ|)⁻¹ ≤ D⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hD (hDy τ ht)
      exact hdec.trans (mul_le_mul_of_nonneg_left hinv hw)
    · rw [hz _ (lt_of_not_ge hcond),zero_mul]
      positivity
  have he (τ : ℝ) : m (q τ) • A (q τ) = k (q τ) • globalShearFamily 4 ε hσ (q τ) := by
    unfold A k tubeWeightedAction
    rw [mul_smul,mul_smul]
  change σ * ‖∫ τ in Icc u v, m (q τ) • A (q τ)‖ ≤ _
  simp_rw [he]
  exact center_slice_op hσ hC _ (center_family_cont ε hσ h) (hs h (abs_le.mpr hh))
    (k ∘ q) (hk.comp hq.measurable) (by positivity) hb'

theorem physical_center_low {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {σ R δ : ℝ} {j : ℕ} {χ : ℝ → ℝ},
    ∀ hσ : 0 < σ, σ ≤ 1 → σ*R=1 →
    δ ≤ 1/(16*shearB ε) → j ≤ 2 → Continuous χ →
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, δ < |x| → χ x = 0) →
    ∀ m : ℝ × ℝ → ℂ, Measurable m → (∀ p, ‖m p‖ ≤ 1) →
    ‖∫ p in strip (shearB ε) σ L σ 1, m p • tubeWeightedAction
      (globalShearFamily 4 ε hσ) ε σ R j χ p‖ ≤ M := by
  obtain ⟨C,hC,hs⟩ := physical_low_uniform ε L
  have hw := fixedTubeWeightConstant_nonneg ε 1 1
  refine ⟨2*L*(fixedTubeWeightConstant ε 1 1 * (1:ℝ)⁻¹ * (2*C)),by positivity,?_⟩
  intro σ R δ j χ hσ hσ1 hσR hδ hj hχ hb hz m hm hmb
  exact weighted_center_strip hε hσ hσ1 hσR hL hδ hj hχ hb hz hm hmb zero_lt_one
    (fun τ _ => le_add_of_nonneg_right (abs_nonneg τ)) hC (hs σ hσ)

#print axioms weighted_center_strip
#print axioms physical_center_low
end Flandrin.OpposingCenter.Pure
