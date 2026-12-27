module
public import ShearVacuumActualBump
public import ShearVacuumAngular
@[expose] public section
/-! An undamped quadratic form estimate on both axis strips. Its
proof only needs the exact damped norm and Schwartz convergence. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount Shear
open scoped Topology ComplexInnerProductSpace
variable {d : ℕ} {b σ : ℝ} {F G : PhysicalH d}

theorem wave_L1 (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    Integrable (wignerPhase F G) (phaseVolume d) := by
  obtain ⟨u,rfl⟩ := hF
  obtain ⟨v,rfl⟩ := hG
  exact schwartz_wignerPhase_integrable u v

theorem zero_damping_limit (hb : 0 < b) (τ t : ℝ) (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    Tendsto (fun σ => weightedForm (dampedShearSymbol b σ τ t) F G)
      (𝓝[>] 0) (𝓝 (weightedForm (dampedShearSymbol b 0 τ t) F G)) := by
  unfold weightedForm
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖wignerPhase F G z‖)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((dampedShearSymbol_integrable hb hσ τ t).aestronglyMeasurable.mul
      (wignerPhase_meas F G).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards with z
    rw [norm_mul,dampedShearSymbol_norm]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff,neg_mul]
    have h : 0 < σ := hσ
    exact neg_nonpos.mpr (by unfold shearS; positivity)
  · exact (wave_L1 hF hG).norm
  · filter_upwards with z
    have h : Continuous (fun σ => dampedShearSymbol b σ τ t z * wignerPhase F G z) := by
      unfold dampedShearSymbol
      fun_prop
    exact h.continuousWithinAt

theorem undamped_norm (hb : 0 < b) {τ t : ℝ} (h : 0 < 1+b*τ^2-t^2/4)
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    ‖weightedForm (dampedShearSymbol b 0 τ t) F G‖ ≤
      (1+b*τ^2-t^2/4)^(-(d:ℝ)/2) * ‖G‖ * ‖F‖ := by
  apply le_of_tendsto (zero_damping_limit hb τ t hF hG).norm
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 0 < σ := hσ
  have he : 1+b*τ^2-t^2/4 ≤ D b (dampFreq σ τ) t + 2*√b*σ :=
    (le_abs_self _).trans ((determinant_gap hb hσ' τ t).trans (le_add_of_nonneg_right (by positivity)))
  let A := dampedShearOperator (d:=d) hb hσ' τ t
  have hn : ‖A‖ ≤ (1+b*τ^2-t^2/4)^(-(d:ℝ)/2) := by
    unfold A
    rw [dampedShear_exact,ShearVacuum.weyl_norm,dampFreq_re]
    exact Real.rpow_le_rpow_of_nonpos h he (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  change ‖weightedForm _ F G‖ ≤ _
  rw [weightedForm,← dampedShearOperator_pair hb hσ']
  refine (norm_inner_le_norm G (A F)).trans ?_
  rw [mul_comm (_ ^ _ : ℝ) ‖G‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((A.le_of_opNorm_le hn) F) (norm_nonneg _)

#print axioms undamped_norm
end Flandrin.InverseCutoff
