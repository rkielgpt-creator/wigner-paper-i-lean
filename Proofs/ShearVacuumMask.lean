module
public import ShearVacuumMixedOperator
@[expose] public section
/-! Bounded frequency multipliers commute with removing truncations.
The scalar bound concerns the whole undamped Schwartz pairing. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount ShearVacuum
open scoped Topology
variable {d : ℕ} {ε R σ C : ℝ} {m : ℝ × ℝ → ℂ}

theorem masked_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℝ × ℝ → V} (hF : Integrable F volume) (hm : Measurable m)
    (h : ∀ p, ‖m p‖ ≤ 1) : Integrable (fun p => m p • F p) volume := by
  apply hF.norm.mono' (hm.aestronglyMeasurable.smul hF.aestronglyMeasurable)
  filter_upwards with p
  change ‖m p • F p‖ ≤ ‖F p‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h _)

theorem masked_tendsto (hd : 0 < d) (hε : 0 < ε) (R : ℝ) (hσ : 0 < σ)
    (hm : Measurable m) (h : ∀ p, ‖m p‖ ≤ 1) :
    Tendsto (fun n => ∫ p, m p • normalizedXYOperator (d:=d) ε R hσ n p) atTop
      (𝓝 (∫ p, m p • uncutXYOperator (d:=d) ε R hσ p)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => ‖uncutXYOperator (d:=d) ε R hσ p‖)
  · exact Eventually.of_forall fun n => (masked_integrable
      (normalizedXYOperator_integrable (d:=d) ε R hσ n) hm h).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun p => by
      rw [normalizedXYOperator_eq_cutFactor,norm_smul,norm_smul]
      exact (mul_le_of_le_one_left (by positivity) (h p)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (cutFactor_norm_le n p))
  · exact (uncutXYOperator_integrable hd hε R hσ).norm
  · exact ae_of_all _ fun p => by
      simp_rw [normalizedXYOperator_eq_cutFactor]
      simpa only [one_smul] using (tendsto_const_nhds (x:=m p)).smul
        ((cutFactor_tendsto p).smul (tendsto_const_nhds (x:=uncutXYOperator (d:=d) ε R hσ p)))

def undampedForm (ε : ℝ) (p : ℝ × ℝ) (F G : PhysicalH d) :=
  weightedForm (dampedShearSymbol (paperB ε) 0
    (angularChange ε p).1 (angularChange ε p).2) F G

theorem masked_remove_damping (hd : 0 < d) (hε : 0 < ε) (hσ : 0 < σ)
    (hm : Measurable m) (h : ∀ p, ‖m p‖ ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ n, ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
      ‖∫ p, m p * normalizedXYWeight σ R n p * undampedForm ε p F G‖ ≤ C * ‖G‖ * ‖F‖) :
    ‖∫ p, m p • uncutXYOperator (d:=d) ε R hσ p‖ ≤ C := by
  apply le_of_tendsto (masked_tendsto hd hε R hσ hm h).norm
  refine Eventually.of_forall fun n => ?_
  change ‖∫ p, m p • normalizedXYOperator (d:=d) ε R hσ n p‖ ≤ C
  simp only [normalizedXYOperator,smul_smul]
  have hi : Integrable (fun p => m p * normalizedXYWeight σ R n p) volume :=
    masked_integrable (normalizedXYWeight_integrable hσ R n) hm h
  exact remove_damping_operator (paperB_pos ε) hσ hi (angularChange ε).continuous_of_finiteDimensional
    hC (hb n)

#print axioms masked_remove_damping
end Flandrin.InverseCutoff
