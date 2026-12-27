module
public import ShearVacuumDamping
@[expose] public section
/-! Frequency mixtures, including the undamped mixture on Schwartz tests. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory FixedCount InverseCutoff
variable {d : ℕ} {b σ : ℝ} {K : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ × ℝ}

def mixture (θ : ℝ × ℝ → ℝ × ℝ) (b σ : ℝ) (K : ℝ × ℝ → ℂ) (z : PhaseX d) : ℂ :=
  ∫ p, K p * dampedShearSymbol b σ (θ p).1 (θ p).2 z

theorem mixture_factor (b σ : ℝ) (K : ℝ × ℝ → ℂ) (z : PhaseX d) :
    mixture θ b σ K z = exp (-(σ:ℂ)*shearS b z) * mixture θ b 0 K z := by
  unfold mixture
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_left_comm,dampedShearSymbol,dampedShearSymbol,← exp_add,ofReal_zero]
  ring_nf

theorem mixture_Fubini (hb : 0 < b) (hσ : 0 ≤ σ) (hK : Integrable K volume) (hθ : Continuous θ)
    {F G : PhysicalH d} (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    Integrable (fun z => mixture θ b σ K z * wignerPhase F G z) (phaseVolume d) ∧
    weightedForm (mixture θ b σ K) F G =
      ∫ p, K p * weightedForm (dampedShearSymbol b σ (θ p).1 (θ p).2) F G := by
  let _ : SFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  have hw : Integrable (wignerPhase F G) (phaseVolume d) := by
    obtain ⟨f,rfl⟩ := hF
    obtain ⟨g,rfl⟩ := hG
    exact schwartz_wignerPhase_integrable f g
  let j (p : ℝ × ℝ) (z : PhaseX d) := K p * dampedShearSymbol b σ (θ p).1 (θ p).2 z * wignerPhase F G z
  have hj : Integrable (Function.uncurry j) (volume.prod (phaseVolume d)) := by
    have hh : Continuous (fun v : (ℝ × ℝ) × PhaseX d => dampedShearSymbol b σ (θ v.1).1 (θ v.1).2 v.2) := by
      unfold dampedShearSymbol shearS shearT
      fun_prop
    apply (hK.norm.mul_prod hw.norm).mono'
    · exact (hK.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable).mul
        hw.aestronglyMeasurable.comp_snd
    filter_upwards with v
    have h₀ : 0 ≤ shearS b v.2 := by unfold shearS; positivity
    have h₁ : Real.exp (-σ*shearS b v.2) ≤ 1 := by
      rw [Real.exp_le_one_iff,neg_mul]
      exact neg_nonpos.mpr (by positivity)
    dsimp only [Function.uncurry,j]
    rw [norm_mul,norm_mul,dampedShearSymbol_norm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) h₁) (norm_nonneg _)
  have hz (z : PhaseX d) : mixture θ b σ K z * wignerPhase F G z = ∫ p, j p z := by
    rw [mixture,← integral_mul_const]
  constructor
  · simp_rw [hz]
    exact hj.integral_prod_right
  · unfold weightedForm
    simp_rw [hz]
    rw [← integral_integral_swap hj]
    unfold j
    simp_rw [mul_assoc, integral_const_mul]

theorem mixture_damping_bound {C : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hK : Integrable K volume) (hθ : Continuous θ)
    (h : testBound (d:=d) (mixture θ b 0 K) C) : testBound (d:=d) (mixture θ b σ K) C := by
  have hi : testL1 (d:=d) (mixture θ b 0 K) :=
    fun _ _ hF hG => (mixture_Fubini hb le_rfl hK hθ hF hG).1
  rw [show mixture (d:=d) θ b σ K = _ from funext (mixture_factor (d:=d) (θ:=θ) b σ K)]
  exact remove_damping hb hσ hi h

#print axioms mixture_Fubini
#print axioms mixture_damping_bound
end Flandrin.ShearVacuum
