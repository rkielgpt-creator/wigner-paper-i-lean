module
public import ShearVacuumStrip
@[expose] public section
/-! Passing to a limit of tensor-product Cauchy weights in the actual
undamped Schwartz form. Domination here is only for fixed damping. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount Wigner.SupplementPV
open scoped Topology Real
variable {d : ℕ} {ε a r : ℝ} {F G : PhysicalH d}

theorem undampedForm_meas (ε : ℝ) (F G : PhysicalH d) :
    StronglyMeasurable (fun p => undampedForm ε p F G) := by
  let _ : SFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  have hc : Continuous (fun z : (ℝ × ℝ) × PhaseX d => dampedShearSymbol (paperB ε) 0
      (angularChange ε z.1).1 (angularChange ε z.1).2 z.2) := by
    have ht := (angularChange ε).continuous_of_finiteDimensional
    unfold dampedShearSymbol shearS shearT
    fun_prop
  exact (hc.stronglyMeasurable.mul ((wignerPhase_meas F G).comp_measurable
    measurable_snd)).integral_prod_right

theorem undampedForm_bound (ε : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) (p) :
    ‖undampedForm ε p F G‖ ≤ ∫ z, ‖wignerPhase F G z‖ ∂phaseVolume d := by
  apply norm_integral_le_of_norm_le (wave_L1 hF hG).norm
  filter_upwards with z
  simp only [norm_mul,dampedShearSymbol_norm,neg_zero,zero_mul,Real.exp_zero,one_mul,le_refl]

structure WeightLimit (X : ℕ → ℝ → ℂ) (f : ℝ → ℂ) : Prop where
  measurable : ∀ j, AEStronglyMeasurable (X j) volume
  limit : ∀ t, ∀ᶠ j in atTop, X j t = f t
  major : ∃ u : ℝ → ℝ, Integrable u volume ∧ ∀ j t, ‖X j t‖ ≤ u t

def pairing (ε : ℝ) (F G : PhysicalH d) (f g : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, f p.1 * g p.2 * undampedForm ε p F G

theorem pairing_limit {X Y : ℕ → ℝ → ℂ} {f g : ℝ → ℂ} (ε : ℝ)
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G)
    (hx : WeightLimit X f) (hy : WeightLimit Y g) :
    Tendsto (fun j => pairing ε F G (X j) (Y j)) atTop (𝓝 (pairing ε F G f g)) := by
  obtain ⟨u,hu,hou⟩ := hx.major
  obtain ⟨v,hv,hov⟩ := hy.major
  let C := ∫ z, ‖wignerPhase F G z‖ ∂phaseVolume d
  have hi := (hu.mul_prod hv).mul_const C
  unfold pairing
  simp only [Measure.volume_eq_prod]
  apply tendsto_integral_of_dominated_convergence _ _ hi
  · intro j
    filter_upwards with p
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hou j p.1) (hov j p.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hou j _))) (undampedForm_bound ε hF hG p) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hou j _)) ((norm_nonneg _).trans (hov j _)))
  · filter_upwards with p
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.limit p.1,hy.limit p.2] with j h₁ h₂
    rw [h₁,h₂]
  · intro j
    exact ((hx.measurable j).comp_fst.mul (hy.measurable j).comp_snd).mul
      (undampedForm_meas ε F G).aestronglyMeasurable

#print axioms pairing_limit
end Flandrin.InverseCutoff
