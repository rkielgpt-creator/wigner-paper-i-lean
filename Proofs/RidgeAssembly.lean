module
public import WeakAssembly
public import AngularDecay

@[expose] public section

/-! Weak angular averages on the full physical space. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

variable {w : ℝ × ℝ → ℂ} (hw : Measurable w) {M : ℝ} (hM : ∀ p, ‖w p‖ ≤ M)
  {h : ℝ} (hh : 0 < h)

def directionOp (t : ℝ) : WaveSpace →L[ℂ] WaveSpace :=
  ridgeOperator (b := fun x => w (t,x))
    (hw.comp (measurable_const.prodMk measurable_id)) (fun x => hM (t,x)) hh t

theorem direction_norm (t : ℝ) : ‖directionOp hw hM hh t‖ ≤ M :=
  ridgeOperator_norm _ _ _ _

private theorem direction_schwartz (u v : 𝓢(ℝ, ℂ)) :
    Integrable (fun t => inner ℂ (v.toLp 2) (directionOp hw hM hh t (u.toLp 2)))
      (volume.restrict (Ioo (-π) π)) := by
  simp only [directionOp, ridgeOperator_inner]
  exact (bounded_angle hw ((norm_nonneg _).trans (hM (0,0))) hM hh u v).2

private theorem dense_angle (A : ℝ → WaveSpace →L[ℂ] WaveSpace)
    (hs : ∀ u v : 𝓢(ℝ, ℂ), Integrable (fun t => inner ℂ (v.toLp 2) (A t (u.toLp 2)))
      (volume.restrict (Ioo (-π) π))) (f g : WaveSpace) :
    AEStronglyMeasurable (fun t => inner ℂ g (A t f)) (volume.restrict (Ioo (-π) π)) := by
  obtain ⟨u,hu⟩ := schwartz_sequence f
  obtain ⟨v,hv⟩ := schwartz_sequence g
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hs (u n) (v n)).aestronglyMeasurable)
  filter_upwards with t
  have ha : Tendsto (fun n => A t ((u n).toLp 2)) atTop (𝓝 (A t f)) :=
    ((A t).continuous.tendsto f).comp hu
  exact hv.inner ha

theorem direction_integrable (f g : WaveSpace) :
    Integrable (fun t => inner ℂ g (directionOp hw hM hh t f))
      (volume.restrict (Ioo (-π) π)) := by
  have hi : Integrable (fun _ : ℝ => M * ‖g‖ * ‖f‖) (volume.restrict (Ioo (-π) π)) :=
    integrable_const _
  exact hi.mono' (dense_angle _ (direction_schwartz hw hM hh) f g)
    (Eventually.of_forall (weak_bound (direction_norm hw hM hh) f g))

def averageOp : WaveSpace →L[ℂ] WaveSpace :=
  (2 * (π : ℂ))⁻¹ • weakIntegral (direction_norm hw hM hh) (direction_integrable hw hM hh)

theorem averageOp_inner (f g : WaveSpace) :
    inner ℂ g (averageOp hw hM hh f) =
      (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, inner ℂ g (directionOp hw hM hh t f) := by
  change inner ℂ g ((2 * (π : ℂ))⁻¹ •
    weakIntegral (direction_norm hw hM hh) (direction_integrable hw hM hh) f) = _
  rw [inner_smul_right, weakIntegral_inner]

theorem averageOp_norm : ‖averageOp hw hM hh‖ ≤ M := by
  have h0 := (norm_nonneg _).trans (hM (0,0))
  rw [averageOp, norm_smul, norm_inv, show (2 * (π:ℂ)) = ↑(2*π:ℝ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (weakIntegral_norm (direction_norm hw hM hh)
    (direction_integrable hw hM hh) h0) (by positivity)).trans ?_
  rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, Real.volume_real_Ioo,
    max_eq_left (by linarith [pi_pos]), show π - -π = 2 * π by ring,
    inv_mul_cancel_left₀ (by positivity)]

theorem averageOp_diagonal (f : 𝓢(ℝ, ℂ)) :
    (inner ℂ (f.toLp 2) (averageOp hw hM hh (f.toLp 2))).re = averagedPair w hh f := by
  rw [averageOp_inner, show (2 * (π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    Complex.re_ofReal_mul]
  simp only [directionOp, ridgeOperator_inner]
  rfl

#print axioms averageOp_inner
#print axioms averageOp_norm
#print axioms averageOp_diagonal
end Wigner.Strip.Interior
