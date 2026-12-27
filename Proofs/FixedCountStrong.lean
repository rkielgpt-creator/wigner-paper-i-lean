module
public import FixedCountUnitary

@[expose] public section

/-! # Strong continuity of the flat unitary action -/
noncomputable section
namespace Flandrin.FixedCount.FlatData
open MeasureTheory Filter Topology InnerProductSpace
variable {ι : Type*} {n : ℕ} [Fintype ι] (D : FlatData ι n)

theorem multiply_dist_sq (t s : ι → ℝ) (f : FlatSpace n) :
    ‖D.multiply t f - D.multiply s f‖ ^ 2 =
      ∫ x, ‖(D.phase t x - D.phase s x) * f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (D.multiply t f) (D.multiply s f), D.multiply_ae t f,
    D.multiply_ae s f] with x h h₁ h₂
  rw [h,Pi.sub_apply,h₁,h₂,← sub_mul,← @norm_sq_eq_re_inner ℂ]

theorem continuous_multiply (f : FlatSpace n) : Continuous (fun t => D.multiply t f) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun t => ‖D.multiply t f - D.multiply s f‖^2) (𝓝 s) (𝓝 0) := by
    simp_rw [D.multiply_dist_sq]
    have hp : MemLp f ((2:ℕ) : ENNReal) volume := by simpa using Lp.memLp f
    have hc := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 s) (μ := volume)
      (F := fun t x => ‖(D.phase t x - D.phase s x) * f x‖^2)
      (f := fun _ => 0) (fun x => 4 * ‖f x‖^2)
    rw [integral_zero] at hc
    apply hc
    · exact Eventually.of_forall fun t => (((D.continuous_phase_x t).aestronglyMeasurable.sub
        (D.continuous_phase_x s).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable f)).norm.pow 2
    · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
      have hb := norm_sub_le (D.phase t x) (D.phase s x)
      rw [D.phase_norm,D.phase_norm] at hb
      rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      gcongr
      nlinarith [norm_nonneg (D.phase t x - D.phase s x)]
    · exact (hp.integrable_norm_pow (by decide)).const_mul _
    · refine Eventually.of_forall fun x => ?_
      have hl : Continuous (fun t => ‖(D.phase t x - D.phase s x) * f x‖ ^ 2) :=
        (((D.continuous_phase_t x).sub continuous_const).mul continuous_const).norm.pow 2
      simpa using hl.tendsto s
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

/-- For every vector in L², the orbit under the unitary action is continuous. -/
theorem continuous_U (f : FlatSpace n) : Continuous (fun t => D.U t f) := by
  rw [continuous_iff_continuousAt]
  intro s
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp ((D.continuous_translate f).tendsto s)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    ((D.continuous_multiply (D.translate s f)).tendsto s)
  have h := h₁.add h₂
  rw [zero_add] at h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
  have hb := norm_sub_le_norm_sub_add_norm_sub (D.multiply t (D.translate t f))
    (D.multiply t (D.translate s f)) (D.multiply s (D.translate s f))
  rw [D.multiply_sub, D.multiply_norm] at hb
  exact hb

#print axioms continuous_U
end Flandrin.FixedCount.FlatData
