module
public import OpposingTubePhysical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real

/-- Distance to the positive caustic in the sharp four-dimensional norm. -/
theorem shear_width_lower {b σ τ t : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (ht : 0 ≤ t) :
    σ + |t - center b τ| ≤ (3+2*b) *
      (Shear.D b (Shear.dampFreq σ τ) t + 2*Real.sqrt b*σ) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hC : 2 ≤ center b τ := by
    unfold Wigner.Opposing.Tube.center
    have h : 1 ≤ Real.sqrt (1 + b*τ^2) :=
      Real.one_le_sqrt.mpr (by nlinarith [mul_nonneg hb0 (sq_nonneg τ)])
    linarith
  let a := 1-t^2/4+b*(σ^2+τ^2)
  let D := Shear.D b (Shear.dampFreq σ τ) t
  have ha : |a| ≤ D := by
    have hsq : Complex.normSq (Shear.dampFreq σ τ) = σ^2+τ^2 := by
      simp [Complex.normSq_apply,Shear.dampFreq,pow_two]
    unfold D Shear.D
    rw [hsq]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; unfold a; exact le_add_of_nonneg_right (by positivity))
  have hx : |t-center b τ| * 2 ≤ |t^2 - center b τ ^ 2| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ t + center b τ by linarith)]
    rw [mul_comm (t+center b τ)]
    exact mul_le_mul_of_nonneg_left (show 2 ≤ t + center b τ by linarith) (abs_nonneg _)
  rw [center_sq hb0,show t^2 - 4*(1+b*τ^2) = 4*(b*σ^2-a) by unfold a;ring,
    abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)] at hx
  have hd := abs_sub (b*σ^2) a
  rw [abs_of_nonneg (by positivity : 0 ≤ b*σ^2)] at hd
  have hD : σ ≤ D+2*Real.sqrt b*σ := by
    nlinarith [(abs_nonneg a).trans ha,Real.one_le_sqrt.mpr hb]
  have hD' : D ≤ D+2*Real.sqrt b*σ := le_add_of_nonneg_right (by positivity)
  have hσ' := mul_le_mul_of_nonneg_left ((show σ^2 ≤ σ by nlinarith).trans hD) hb0
  change _ ≤ (3+2*b)*(D+2*Real.sqrt b*σ)
  linarith

/-- The scalar majorant has a computable integral on each time slice. -/
theorem shear_slice_pointwise {ε σ τ t : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) :
    ‖globalShearFamily 4 ε hσ (τ,t)‖ ≤
      ((3+2*shearB ε)^2/σ^2) * (1+(σ⁻¹*(t-center (shearB ε) τ))^2)⁻¹ := by
  let b := shearB ε
  let r := Shear.D b (Shear.dampFreq σ τ) t + 2*Real.sqrt b*σ
  have hb : 1 ≤ b := shearB_one_le ε
  have h := shear_width_lower (τ:=τ) hb hσ hσ1 ht
  have hr : 0 < r := by
    exact add_pos_of_pos_of_nonneg (Shear.D_pos (paperB_pos ε) (by simpa using hσ) t) (by positivity)
  let d := t-center b τ
  have hl : σ^2+d^2 ≤ ((3+2*b)*r)^2 := by
    refine le_trans (b := (σ+|d|)^2) ?_ (pow_le_pow_left₀ (by positivity) h 2)
    nlinarith [sq_abs d,mul_nonneg hσ.le (abs_nonneg d)]
  unfold globalShearFamily
  rw [dampedShear_exact,ShearVacuum.weyl_norm,Shear.dampFreq_re]
  change r^(-(4:ℝ)/2) ≤ (3+2*b)^2/σ^2 * (1+(σ⁻¹*d)^2)⁻¹
  rw [show -(4:ℝ)/2= -2 by norm_num,Real.rpow_neg hr.le,Real.rpow_two]
  have hi : 0 < 1+(σ⁻¹*d)^2 := by positivity
  rw [←div_eq_mul_inv,le_div_iff₀ hi,le_div_iff₀ (sq_pos_of_pos hσ)]
  field_simp [hσ.ne',hr.ne']
  nlinarith

theorem tube_slice_bound {ε σ R δ : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) (τ : ℝ) :
    ‖∫ t in Ioi (0:ℝ), tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ (τ,t)‖ ≤
    fixedTubeWeightConstant ε σ R * ((3+2*shearB ε)^2 / σ^2) * (π / |σ⁻¹|) := by
  let W := fixedTubeWeightConstant ε σ R
  let L := (3+2*shearB ε)^2 / σ^2
  let c := Wigner.Opposing.Tube.center (shearB ε) τ
  let P := fun t : ℝ => (1+(σ⁻¹*(t-c))^2)⁻¹
  have hw : 0 ≤ W := fixedTubeWeightConstant_nonneg _ _ _
  have hl : 0 ≤ L := by unfold L; positivity
  have hp (t : ℝ) : 0 ≤ P t := by unfold P; positivity
  have hi : Integrable (fun t => W*L*P t) volume :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).comp_sub_right c).const_mul (W*L)
  refine le_trans (norm_integral_le_of_norm_le hi.restrict ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hc : absoluteTubeCond ε δ (τ,t)
    · have hwt : ‖tubeWeight ε σ τ t R j‖ ≤ W := by
        refine (weightedTube_linear_decay (R:=R) hσ hσ1 hδ hj (τ,t) hc).trans ?_
        exact mul_le_of_le_one_right hw (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg τ)))
      have hOp : ‖globalShearFamily 4 ε hσ (τ,t)‖ ≤ L * P t :=
        shear_slice_pointwise hσ hσ1 (le_of_lt ht)
      rw [tubeWeightedAction,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hχ _).1]
      refine (mul_le_of_le_one_left (by positivity) (hχ _).2).trans ?_
      rw [mul_assoc W L]
      exact mul_le_mul hwt hOp (norm_nonneg _) hw
    · rw [tubeWeightedAction,hχsupp _ (lt_of_not_ge hc),Complex.ofReal_zero,norm_smul,norm_zero,zero_mul]
      exact mul_nonneg (mul_nonneg hw hl) (hp t)
  · refine (setIntegral_le_integral hi (Filter.Eventually.of_forall
      (fun t => mul_nonneg (mul_nonneg hw hl) (hp t)))).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    exact (integral_sub_right_eq_self (fun x : ℝ => (1+(σ⁻¹*x)^2)⁻¹) c).trans
      (integral_univ_inv_one_add_mul_sq _)

/-- The unscaled positive frequency integral over the first temporal strip.
The constant is independent of the level R, cutoff profile and spectator count. -/
theorem short_time_uniform {ε R δ : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hε : 0 < ε) (hR : 1 ≤ R) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχc : Continuous χ) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) :
    ‖∫ p in (Ioc (0:ℝ) (2*R⁻¹)) ×ˢ Ioi (0:ℝ),
        tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr (zero_lt_one.trans_le hR)))
          ε R⁻¹ R j χ p‖ ≤
      2 * fixedTubeWeightConstant ε 1 1 * (3 + 2 * shearB ε)^2 * π := by
  have hR0 := zero_lt_one.trans_le hR
  have hs := inv_pos.mpr hR0
  have hs1 := inv_le_one_of_one_le₀ hR
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hs hs1 hδ hj hχc hχ hχsupp
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi.integrableOn]
  let B := fixedTubeWeightConstant ε R⁻¹ R * ((3+2*shearB ε)^2/(R⁻¹)^2) * (π/|(R⁻¹)⁻¹|)
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Filter.Eventually.of_forall (fun τ => tube_slice_bound χ hs hs1 hδ hj hχ hχsupp τ))).trans_eq ?_
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  unfold B fixedTubeWeightConstant
  rw [inv_mul_cancel₀ hR0.ne',one_mul,inv_inv,abs_of_pos hR0]
  field_simp

#print axioms shear_width_lower
#print axioms shear_slice_pointwise
#print axioms tube_slice_bound
#print axioms short_time_uniform
end Flandrin.OpposingGlobal

namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

/-- Removing the first temporal strip leaves an estimate uniform in all levels. -/
theorem positive_quadrant_from_long_times {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ), tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  intro j hj
  obtain ⟨δ₀,hδ₀,hbound⟩ := hTube j hj
  let δ := min δ₀ (1/(16*shearB ε))
  have hβ := shearB_one_le ε
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hwidth : δ ≤ 1/(16*shearB ε) := min_le_right _ _
  have hsub : Icc (-δ) δ ⊆ Icc (-δ₀) δ₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨δ,hδ,?_⟩
  intro χ hχ hs hb
  obtain ⟨C,hC,hB⟩ := hbound χ hχ (hs.trans hsub) hb
  have hw := fixedTubeWeightConstant_nonneg ε 1 1
  refine ⟨2 * fixedTubeWeightConstant ε 1 1 * (3+2*shearB ε)^2 * π+C,by positivity,?_⟩
  intro R hR
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ (inv_le_one_of_one_le₀ hR)
    hwidth hj hχ.continuous hb (cutoff_zero_beyond_support hs)
  let S := Ioc (0:ℝ) (2*R⁻¹) ×ˢ Ioi (0:ℝ)
  let T := Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ)
  have hd : Disjoint S T := by
    exact disjoint_left.mpr (fun _ h₁ h₂ => (not_lt.mpr h₁.1.2) h₂.1)
  have hu : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} = S ∪ T := by
    ext p
    simp only [S,T,mem_setOf_eq,mem_union,mem_prod,mem_Ioc,mem_Ioi]
    have : 0 < 2*R⁻¹ := by positivity
    grind
  rw [hu,setIntegral_union hd (measurableSet_Ioi.prod measurableSet_Ioi) hi.integrableOn hi.integrableOn]
  exact (norm_add_le _ _).trans (add_le_add
    (short_time_uniform χ hε hR hwidth hj hχ.continuous hb (cutoff_zero_beyond_support hs)) (hB R hR))

#print axioms positive_quadrant_from_long_times
end Flandrin.OpposingGlobal
