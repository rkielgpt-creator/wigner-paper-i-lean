module
public import WignerTubeTailCauchyAstra
public import WignerTubeTailNormAstra

@[expose] public section
/-! Absolute integration over the discarded high-frequency ranges of
supplement §6.4. This works directly with the full physical operators.
In particular it requires neither a lower bound on |γ| in the high-τ
range nor truncation at a finite upper dyadic scale. -/
noncomputable section
namespace Flandrin.OpposingGlobal.Tail
open MeasureTheory Real Wigner.Opposing.Tube

def discarded (ε w c : ℝ) (p : ℝ × ℝ) : Prop :=
  w ≤ |p.1| ∨ c ≤ |p.1| * |gamma (shearB ε) p.1 p.2|

def vertical (c τ : ℝ) : ℝ := c/(1+|τ|)

theorem vertical_pos {c : ℝ} (hc : 0 < c) (τ : ℝ) : 0 < vertical c τ := by
  unfold vertical; positivity

def majorant (ε σ w c M : ℝ) (p : ℝ × ℝ) : ℝ :=
  2*budget ε M/(w^2*σ) * envelope w (fun _ => σ) (center (shearB ε)) p +
  4*budget ε M/c * envelope 1 (vertical c) (center (shearB ε)) p

theorem majorant_nonneg (ε : ℝ) {σ w c M : ℝ} (hσ : 0 < σ) (hw : 0 < w) (hc : 0 < c)
    (hM : 0 ≤ M) (p : ℝ × ℝ) : 0 ≤ majorant ε σ w c M p := by
  have hk := budget_nonneg ε hM
  exact add_nonneg
    (mul_nonneg (by positivity) (envelope_nonneg hw (fun _ => hσ) _ p))
    (mul_nonneg (by positivity) (envelope_nonneg zero_lt_one (vertical_pos hc) _ p))

theorem majorant_integrable_mass (ε M : ℝ) {σ w c : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (hc : 0 < c) :
    Integrable (majorant ε σ w c M) (volume : Measure (ℝ × ℝ)) ∧
    (∫ p : ℝ × ℝ, majorant ε σ w c M p) =
      (2*budget ε M/(w^2*σ) + 4*budget ε M/c) * (2*π^2) := by
  have hm : Measurable (center (shearB ε)) := by
    unfold center; fun_prop
  have hv : Measurable (vertical c) := by unfold vertical; fun_prop
  have h₁ := (envelope_integrable hw (fun _ => hσ) measurable_const hm).const_mul
    (2*budget ε M/(w^2*σ))
  have h₂ := (envelope_integrable zero_lt_one (vertical_pos hc) hv hm).const_mul
    (4*budget ε M/c)
  refine ⟨h₁.add h₂, ?_⟩
  unfold majorant
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    envelope_mass hw (fun _ => hσ) measurable_const hm,
    envelope_mass zero_lt_one (vertical_pos hc) hv hm, add_mul]

theorem discarded_bound {ε σ R δ M w c : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσR : σ*R = 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2) (hχ : ∀ u, |χ u| ≤ M)
    (hχsupp : ∀ u, δ < |u| → χ u = 0) (hw : 0 < w) (hc : 0 < c)
    {p : ℝ × ℝ} (hp : discarded ε w c p) :
    ‖tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ p‖ ≤ majorant ε σ w c M p := by
  have hM := (abs_nonneg (χ 0)).trans (hχ 0)
  have hk := budget_nonneg ε hM
  by_cases ht : absoluteTubeCond ε δ p
  · have h := tube_pointwise hσ hσ1 hσR hδ hj hχ ht
    have hu : |p.1| ≤ 1+|p.1| := le_add_of_nonneg_left zero_le_one
    rcases hp with hτ|hγ
    · refine le_add_of_le_of_nonneg ?_
        (mul_nonneg (by positivity) (envelope_nonneg zero_lt_one (vertical_pos hc) _ _))
      exact (high_comparison hw hσ hu (hτ.trans hu) (norm_nonneg _) h).trans
        (mul_le_mul_of_nonneg_left (envelope_single hw (fun _ => hσ) (center (shearB ε)) p)
          (by positivity))
    · refine le_add_of_nonneg_of_le
        (mul_nonneg (by positivity) (envelope_nonneg hw (fun _ => hσ) _ _)) ?_
      have h₁ : 1 ≤ 1+|p.1| := le_add_of_nonneg_right (abs_nonneg _)
      have hv : vertical c p.1 ≤ |tubeCoordinate ε p| := by
        unfold vertical
        rw [div_le_iff₀ (by positivity),mul_comm]
        exact hγ.trans (gamma_comparison hδ ht)
      have h₂ := detuned_comparison (vertical_pos hc p.1) hσ hu h₁ hv (norm_nonneg _) h
      rw [show (1+|p.1|)*vertical c p.1 = c by unfold vertical; field_simp] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_left
        (envelope_single zero_lt_one (vertical_pos hc) (center (shearB ε)) p) (by positivity))
  · have hz := hχsupp (tubeCoordinate ε p) (lt_of_not_ge ht)
    unfold tubeWeightedAction
    rw [hz,Complex.ofReal_zero,norm_smul,norm_zero,zero_mul]
    exact majorant_nonneg ε hσ hw hc hM p

def allowance (ε M a c : ℝ) : ℝ :=
  (2*budget ε M/a^2 + 4*budget ε M/c) * (2*π^2)

/-- Absolute norm bound, including arbitrary bounded measurable complex
masks. The horizontal threshold is a fixed multiple of √R, so whole
smooth dyadic blocks may be taken even if their supports cross √R. -/
theorem uniform_discarded_tube {ε σ R δ M a c B : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hR : 1 ≤ R) (hσR : σ*R = 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2) (hχc : Continuous χ)
    (hχ : ∀ u, |χ u| ≤ M) (hχsupp : ∀ u, δ < |u| → χ u = 0)
    (ha : 0 < a) (hc : 0 < c) {m : ℝ × ℝ → ℂ} (hm : Measurable m)
    (hmB : ∀ p, ‖m p‖ ≤ B) (hms : ∀ p, m p ≠ 0 → discarded ε (a*√R) c p) :
    let F := fun p : ℝ × ℝ => m p • tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ p
    Integrable F (volume : Measure (ℝ × ℝ)) ∧
    (∫ p : ℝ × ℝ, ‖F p‖) ≤ B * allowance ε M a c ∧
    ‖∫ p : ℝ × ℝ, F p‖ ≤ B * allowance ε M a c := by
  intro F
  have hB := (norm_nonneg (m 0)).trans (hmB 0)
  have hM := (abs_nonneg (χ 0)).trans (hχ 0)
  have hσ1 : σ ≤ 1 := by nlinarith only [hσR,mul_le_mul_of_nonneg_left hR hσ.le]
  have hw : 0 < a*√R := by positivity
  obtain ⟨hi,hg⟩ := majorant_integrable_mass ε M hσ hw hc
  have hscale : (a*√R)^2*σ = a^2 := by
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hR), mul_assoc, mul_comm R, hσR, mul_one]
  rw [hscale] at hg
  have hF : AEStronglyMeasurable F (volume : Measure (ℝ × ℝ)) :=
    hm.aestronglyMeasurable.smul
      (weightedPhysicalTube_continuous 4 hε hσ R j hχc).aestronglyMeasurable
  have hbound (p : ℝ × ℝ) : ‖F p‖ ≤ B * majorant ε σ (a*√R) c M p := by
    unfold F
    rw [norm_smul]
    by_cases hp : m p = 0
    · rw [hp,norm_zero,zero_mul]
      exact mul_nonneg hB (majorant_nonneg ε hσ hw hc hM p)
    exact mul_le_mul (hmB p) (discarded_bound hσ hσ1 hσR hδ hj hχ hχsupp hw hc (hms p hp))
      (norm_nonneg _) hB
  have hiF := (hi.const_mul B).mono' hF (Filter.Eventually.of_forall hbound)
  have hL : (∫ p : ℝ × ℝ, ‖F p‖) ≤ B * allowance ε M a c := by
    refine (integral_mono hiF.norm (hi.const_mul B) hbound).trans_eq ?_
    rw [integral_const_mul, hg]; rfl
  exact ⟨hiF,hL,(norm_integral_le_integral_norm F).trans hL⟩

theorem allowance_nonneg (ε : ℝ) {M a c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    0 ≤ allowance ε M a c := by
  have hk := budget_nonneg ε hM
  unfold allowance; positivity

theorem discarded_measurable (ε w c : ℝ) : MeasurableSet {p | discarded ε w c p} := by
  have hm : Measurable (fun p : ℝ × ℝ => |p.1| * |gamma (shearB ε) p.1 p.2|) := by
    unfold gamma; fun_prop
  have ht : Measurable (fun p : ℝ × ℝ => |p.1|) := by fun_prop
  exact (measurableSet_le (measurable_const (a:=w)) ht).union
    (measurableSet_le (measurable_const (a:=c)) hm)

/-- Any measurable portion of the discarded region. -/
theorem discarded_uniform {ε R δ a c : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hε : 0 < ε) (hR : 1 ≤ R) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχc : Continuous χ) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) (ha : 0 < a) (hc : 0 < c)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsub : ∀ p ∈ s, discarded ε (a*√R) c p) :
    ‖∫ p in s, tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr (zero_lt_one.trans_le hR)))
      ε R⁻¹ R j χ p‖ ≤ allowance ε 1 a c := by
  have hR0 := zero_lt_one.trans_le hR
  have hσ := inv_pos.mpr hR0
  have hw : 0 < a*√R := by positivity
  have hχ' (u : ℝ) : |χ u| ≤ 1 := by rw [abs_of_nonneg (hχ u).1]; exact (hχ u).2
  obtain ⟨hi,hg⟩ := majorant_integrable_mass ε 1 hσ hw hc
  have hscale : (a*√R)^2*R⁻¹ = a^2 := by
    rw [mul_pow,Real.sq_sqrt hR0.le,mul_assoc,mul_inv_cancel₀ hR0.ne',mul_one]
  rw [hscale] at hg
  have hA := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ
    (inv_le_one_of_one_le₀ hR) hδ hj hχc hχ hχsupp
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae hA.norm.integrableOn hi.integrableOn ?_).trans
    ((setIntegral_le_integral hi (Filter.Eventually.of_forall
      (majorant_nonneg ε hσ hw hc zero_le_one))).trans_eq hg)
  exact (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun p hp =>
    discarded_bound hσ (inv_le_one_of_one_le₀ hR) (inv_mul_cancel₀ hR0.ne')
      hδ hj hχ' hχsupp hw hc (hsub p hp))

end Flandrin.OpposingGlobal.Tail
