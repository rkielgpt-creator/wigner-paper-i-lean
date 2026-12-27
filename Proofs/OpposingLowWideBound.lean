module
public import OpposingLowWideArea

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal

theorem retained_wide_pointwise {e L R l c q K δ : ℝ} {p : ℝ × ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hR : 1 ≤ R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hq : 0 < q) (hK : 0 < K) (hδ : δ ≤ 1/(16*shearB e))
    (hj : j ≤ 2) (hb : ∀ x, |χ x| ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hp : p ∈ retainedQuadrant) (hm : retainedWideBand e L R l c q K p ≠ 0) :
    ‖retainedAction e R hR j χ p‖ ≤ Tail.budget e 1 / (K*q/4)^2 := by
  have hR0 := zero_lt_one.trans_le hR
  by_cases ht : absoluteTubeCond e δ p
  · have hd := (retained_wide_box hR0 hl hc hsmall hq hK hp hm).2.1
    have he := Tail.tube_pointwise (inv_pos.mpr hR0) (inv_le_one_of_one_le₀ hR)
      (inv_mul_cancel₀ hR0.ne') hδ hj hb ht
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ he
    apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
    · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    · exact pow_le_pow_left₀ (by positivity)
        (hd.trans (le_add_of_nonneg_left (inv_pos.mpr hR0).le)) 2
  · rw [retainedAction,tubeWeightedAction,hz _ (lt_of_not_ge ht),Complex.ofReal_zero,
      zero_smul ℂ (tubeWeight e R⁻¹ p.1 p.2 R j • globalShearFamily 4 e (inv_pos.mpr hR0) p),
      norm_zero]
    exact div_nonneg (Tail.budget_nonneg _ zero_le_one) (sq_nonneg _)

/-- Direct absolute estimate for a single Cartesian block. -/
theorem retained_wide_bound {e L R l c q K δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hR : 1 ≤ R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hq : 0 < q) (hK : 0 < K) (hδ : δ ≤ 1/(16*shearB e))
    (hj : j ≤ 2) (hb : ∀ x, |χ x| ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0) :
    ‖retainedWideOp e L R l c q K hR j χ‖ ≤ 128*Tail.budget e 1/K := by
  let A := retainedAction e R hR j χ
  let m := retainedWideBand e L R l c q K
  let F := retainedQuadrant.indicator (retainedMasked A m)
  have hQ : MeasurableSet retainedQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hz' (p : ℝ × ℝ) (h : m p = 0) : retainedMasked A m p = 0 := by
    rw [retainedMasked,h,Complex.ofReal_zero]
    exact zero_smul ℂ (A p)
  have hF (p : ℝ × ℝ) (h : p ∉ retainedWideBox q K) : F p = 0 := by
    by_cases hp : p ∈ retainedQuadrant
    · unfold F
      rw [indicator_of_mem hp]
      exact hz' p (by_contra fun hn => h
        (retained_wide_box (zero_lt_one.trans_le hR) hl hc hsmall hq hK hp hn).1)
    · exact indicator_of_notMem hp _
  have hnn := Tail.budget_nonneg e zero_le_one
  have hsize : volume (retainedWideBox q K) < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  rw [retainedWideOp,retainedIntegral,←integral_indicator hQ,←setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  refine (norm_setIntegral_le_of_norm_le_const (C:=Tail.budget e 1 / (K*q/4)^2) hsize ?_).trans_eq ?_
  · intro p _
    change ‖F p‖ ≤ _
    unfold F
    by_cases hp : p ∈ retainedQuadrant
    · rw [indicator_of_mem hp]
      by_cases hm : m p = 0
      · rw [hz' p hm,norm_zero]; positivity
      have hb' := retained_wide_band_range e L R l c q K p
      rw [retainedMasked,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb'.2).trans
        (retained_wide_pointwise hR hl hc hsmall hq hK hδ hj hb hz hp hm)
    · rw [indicator_of_notMem hp,norm_zero]; positivity
  · rw [retained_wide_box_volume hq hK]
    field_simp
    ring

#print axioms retained_wide_pointwise
#print axioms retained_wide_bound
end Wigner.Opposing.Tube
