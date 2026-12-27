module
public import CarrierGlue
public import CarrierAbsorb
public import CarrierMoment

@[expose] public section

/-! Transfer exponential decay of the truncated first moment to the actual
height. No global bound on the height is needed. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

theorem scaled_height_comparison {f : ℝ → ℝ} (hf : Continuous f)
    {a M σ x : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hs : σ^2 = a/M)
    (hL : 1 ≤ a*M) (hx : |x| ≤ 2) (hb : ∀ y : ℝ, |y| ≤ 3 → |f (a*y)| ≤ M/8) :
    ‖gaussianH (scaledHeight f a) (a*M) x -
      gaussianH (fun y => (heightMoment σ M (f (a*y)) : ℂ)) (a*M) x‖ ≤
      √2 * (4*M*exp (-(a*M)/32)+(M/2)*exp (-(a*M/2))) := by
  have hu : Continuous (fun t : ℝ => f (a*t)) := hf.comp (continuous_const.mul continuous_id)
  have hv : Continuous (fun t : ℝ => (heightMoment σ M (f (a*t)):ℂ)) :=
    Complex.continuous_ofReal.comp ((heightMoment_continuous σ M).comp hu)
  have hm : Measurable (scaledHeight f a) :=
    (Complex.continuous_ofReal.comp hu).measurable.indicator measurableSet_Icc
  apply gaussianH_local_error (D := M/2) (one_pos.trans_le hL) hx (by positivity) (by positivity)
    hm.aestronglyMeasurable hv.aestronglyMeasurable
  · intro y
    by_cases h : |y| ≤ 3
    · rw [scaledHeight, indicator_of_mem (abs_le.mp h), Complex.norm_real, Real.norm_eq_abs]
      linarith [hb y h]
    · rw [scaledHeight, indicator_of_notMem (mt abs_le.mpr h),norm_zero]
      positivity
  · intro y
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact heightMoment_bound hσ hM _
  · intro y hy
    rw [scaledHeight, indicator_of_mem (abs_le.mp hy),norm_sub_rev,← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact heightMoment_scaled hσ hM hs hL (hb y hy)
  · intro y hy
    rw [scaledHeight, indicator_of_notMem (mt abs_le.mpr hy.not_ge),zero_sub,norm_neg,
      Complex.norm_real,Real.norm_eq_abs]
    exact heightMoment_bound hσ hM _

#print axioms scaled_height_comparison

theorem entire_of_moment_decay {f : ℝ → ℝ} (hf : Continuous f)
    {c : ℝ} (hc : 0 < c)
    (hdec : ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x| ≤ 2 →
      ‖gaussianH (fun y => (heightMoment (√(a/M)) M (f (a*y)):ℂ)) (a*M) x‖ ≤
        2*M*exp (-c*(a*M))) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  obtain ⟨d,hd,hsmall⟩ := height_decay_absorb hc
  apply entire_of_scaled_decay hf
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,hdec] with a ha hM
  have hp : 0 < a := one_pos.trans_le ha
  have hu : Continuous (fun t : ℝ => f (a*t)) := hf.comp (continuous_const.mul continuous_id)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(-3:ℝ)) (b:=3)).exists_bound_of_continuousOn hu.continuousOn
  have htend : Tendsto (fun L : ℝ => L/a) atTop atTop := tendsto_id.atTop_div_const hp
  filter_upwards [eventually_ge_atTop 1,hsmall,htend.eventually hM,
    htend.eventually (eventually_ge_atTop (8*K))] with L hL habs hdec' hbig
  intro x hx
  let M := L/a
  have hLp := one_pos.trans_le hL
  have hMp : 0 < M := div_pos hLp hp
  have he : a*M = L := mul_div_cancel₀ L hp.ne'
  have hmL : M ≤ L := div_le_self hLp.le ha
  have hσ : 0 < √(a/M) := by positivity
  have hbk (y : ℝ) (hy : |y| ≤ 3) : |f (a*y)| ≤ M/8 := by
    have h := hK y (abs_le.mp hy)
    rw [Real.norm_eq_abs] at h
    change 8*K ≤ M at hbig
    linarith
  have hcmp := scaled_height_comparison hf hMp hσ (sq_sqrt (div_pos hp hMp).le)
    (by rwa [he]) hx hbk
  have hd' := hdec' x hx
  rw [he] at hcmp
  rw [show a * (L/a) = L from he] at hd'
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hcmp hd').trans (habs M hMp hmL))

#print axioms entire_of_moment_decay
end Wigner.NegativeCorrection
