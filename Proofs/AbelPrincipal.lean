module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Symmetric principal values and Abel regularization

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's real boundary value step in `setup.tex` lines 93 and 112-123
(bp:interior, blob 690a0efe64ac94f9c8ef0b3c5302a433a8db7791).

Both odd kernels annihilate a constant on a centered interval. Subtract
that constant there, then use the continuous divided difference at the
pole to dominate the remaining integrands uniformly in the scale.
-/

noncomputable section
namespace Wigner.Fock
open Set Filter MeasureTheory Topology

variable {a b x d : ℝ} {f : ℝ → ℝ}

/-- An odd kernel integrates to zero on a symmetric subinterval. -/
private lemma centered_odd (hd : 0 < d) (ha : a ≤ x - d) (hb : x + d ≤ b)
    (c : ℝ) (K : ℝ → ℝ) (hK : ∀ t, K (-t) = -K t) :
    (∫ u in a..b, (Ioc (x - d) (x + d)).indicator (fun v => c * K (x - v)) u) = 0 := by
  have he := intervalIntegral.integral_comp_neg (a := -d) (b := d) K
  simp_rw [hK, intervalIntegral.integral_neg, neg_neg] at he
  have hz : (∫ t in -d..d, K t) = 0 := by linarith
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ b),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc ha hb),
    ← intervalIntegral.integral_of_le (by linarith : x - d ≤ x + d),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left,
    show x - (x + d) = -d by ring, show x - (x - d) = d by ring, hz, mul_zero]

/-- The divided difference bounds the central part. Outside it the distance
to the pole is at least `d`. -/
private lemma centered_bound (hd : 0 < d) (K : ℝ → ℝ)
    (hK : ∀ t, |t * K t| ≤ 1) (u : ℝ) :
    ‖(f u - (Ioc (x - d) (x + d)).indicator (fun _ => f x) u) * K (x - u)‖ ≤
      |dslope f x u| + |f u| / d := by
  rw [Real.norm_eq_abs]
  by_cases hu : u ∈ Ioc (x - d) (x + d)
  · rw [indicator_of_mem hu, ← sub_smul_dslope, smul_eq_mul, mul_comm (u - x),
      mul_assoc, abs_mul, abs_mul, abs_sub_comm u x, ← abs_mul]
    exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (abs_nonneg _) (hK _))
      (div_nonneg (abs_nonneg _) hd.le)
  · have hu' : d ≤ |x - u| := by
      by_contra! h
      rw [abs_lt] at h
      exact hu ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hu, sub_zero, abs_mul]
    refine le_add_of_nonneg_of_le (abs_nonneg _) ((le_div_iff₀ hd).mpr ?_)
    rw [mul_assoc, mul_comm _ d]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans (by rw [← abs_mul]; exact hK _))

/-- The limit after subtracting the centered constant is common to both kernels. -/
private lemma tendsto_odd_integral (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableAt ℝ f x) (hd' : 0 < d) (ha : a ≤ x - d) (hb : x + d ≤ b)
    (K : ℝ → ℝ → ℝ)
    (hi : ∀ s, 0 < s → IntervalIntegrable (fun u => K s (x - u)) volume a b)
    (ho : ∀ s t, K s (-t) = -K s t)
    (hk : ∀ s, 0 < s → ∀ t, |t * K s t| ≤ 1)
    (hl : ∀ t, Tendsto (fun s => K s t) (𝓝[>] 0) (𝓝 t⁻¹)) :
    Tendsto (fun s => ∫ u in a..b, f u * K s (x - u)) (𝓝[>] 0)
      (𝓝 (∫ u in a..b, (f u - (Ioc (x - d) (x + d)).indicator (fun _ => f x) u) *
        (x - u)⁻¹)) := by
  have hab : a ≤ b := (hx.1.trans hx.2).le
  let g (u : ℝ) := f u - (Ioc (x - d) (x + d)).indicator (fun _ => f x) u
  have hg : AEStronglyMeasurable g (volume.restrict (uIoc a b)) :=
    (hf.intervalIntegrable_of_Icc hab).def'.aestronglyMeasurable.sub
      (aestronglyMeasurable_const.indicator measurableSet_Ioc)
  have hc := (continuousOn_dslope (Icc_mem_nhds hx.1 hx.2)).mpr ⟨hf, hd⟩
  have ht : Tendsto (fun s => ∫ u in a..b, g u * K s (x - u)) (𝓝[>] 0)
      (𝓝 (∫ u in a..b, g u * (x - u)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u => |dslope f x u| + |f u| / d) ?_ ?_
      ((hc.abs.add (hf.abs.div_const d)).intervalIntegrable_of_Icc hab) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hg.mul (hi s hs).def'.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall fun u _ => centered_bound hd' (K s) (hk s hs) u
    · exact Eventually.of_forall fun u _ => (hl (x - u)).const_mul (g u)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (u : ℝ) : g u * K s (x - u) = f u * K s (x - u) -
      (Ioc (x - d) (x + d)).indicator (fun v => f x * K s (x - v)) u := by
    rw [indicator_mul_left, ← sub_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_sub
    ((hi s hs).continuousOn_mul (by rwa [uIcc_of_le hab]))
    (intervalIntegrable_iff.mpr (((hi s hs).const_mul (f x)).def'.indicator measurableSet_Ioc)),
    centered_odd hd' ha hb (f x) (K s) (ho s), sub_zero]

private lemma cut_integrable (a b x : ℝ) {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun u => if s < |x - u| then (x - u)⁻¹ else 0) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => s⁻¹) intervalIntegrable_const
    ?_ (Eventually.of_forall fun u => ?_)
  · apply Measurable.aestronglyMeasurable
    exact Measurable.ite
      (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet
      (measurable_const.sub measurable_id).inv measurable_const
  · dsimp only
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_inv]
      exact (inv_le_inv₀ (hs.trans h) hs).mpr h.le
    · rw [abs_zero]
      exact inv_nonneg.mpr hs.le

/-- For an interior point of differentiability the sharp symmetric cutoff and
the real part of the Abel regularization differ by a quantity tending to zero. -/
theorem abel_principal (hx : x ∈ Ioo a b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun s : ℝ => (∫ u in a..b, if s < |x - u| then f u / (x - u) else 0) -
      (∫ u in a..b, f u * (x - u) / ((x - u) ^ 2 + s ^ 2))) (𝓝[>] 0) (𝓝 0) := by
  let d := min (x - a) (b - x)
  have hd' : 0 < d := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have ha : a ≤ x - d := by linarith [show d ≤ x - a from min_le_left _ _]
  have hb : x + d ≤ b := by linarith [show d ≤ b - x from min_le_right _ _]
  have h := tendsto_odd_integral hx hf hd hd' ha hb
  have hcut := h (fun s t => if s < |t| then t⁻¹ else 0) (fun s hs => cut_integrable a b x hs)
    (by intro s t; by_cases hst : s < |t| <;> simp [hst])
    (by
      intro s hs t
      split_ifs with ht
      · rw [mul_inv_cancel₀ (abs_pos.mp (hs.trans ht)), abs_one]
      · simp)
    (by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (abs_pos.mpr ht))] with s hs
      exact (ite_eq_left hs).symm)
  have habel := h (fun s t => t / (t ^ 2 + s ^ 2))
    (by
      intro s hs
      apply Continuous.intervalIntegrable
      refine Continuous.div (f := fun u : ℝ => x - u)
        (g := fun u : ℝ => (x - u) ^ 2 + s ^ 2) (by fun_prop) (by fun_prop) ?_
      intro u
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hs)))
    (by intro s t; simp [neg_div])
    (by
      intro s hs t
      rw [← mul_div_assoc, ← sq, abs_div, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by positivity : 0 < t ^ 2 + s ^ 2)]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg s)))
    (by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      have hc : ContinuousAt (fun s : ℝ => t / (t ^ 2 + s ^ 2)) 0 := by
        refine ContinuousAt.div (f := fun _ : ℝ => t)
          (g := fun s : ℝ => t ^ 2 + s ^ 2) continuousAt_const (by fun_prop) ?_
        simp [ht]
      convert hc.continuousWithinAt.tendsto using 2
      simp [sq, ht, div_eq_mul_inv])
  simpa only [sub_self, mul_ite, mul_zero, ← div_eq_mul_inv, ← mul_div_assoc] using hcut.sub habel

end Wigner.Fock
