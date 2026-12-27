module
public import ShearVacuumContraction
public import InverseUncutAssemblyDot
@[expose] public section
/-! Uniform bounds on the undamped Schwartz form imply the identical
bound after multiplication by the full shear Gaussian. -/
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory FixedCount InverseCutoff
variable {d : ℕ} {a b σ C : ℝ} {m : PhaseX d → ℂ}

def testBound (m : PhaseX d → ℂ) (C : ℝ) : Prop :=
  ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
    ‖weightedForm m F G‖ ≤ C * ‖G‖ * ‖F‖

def testL1 (m : PhaseX d → ℂ) : Prop :=
  ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
    Integrable (fun z => m z * wignerPhase F G z) (phaseVolume d)

theorem testL1_factor {v : PhaseX d → Vec d} (hv : Continuous v) (ha : 0 < a)
    (hi : testL1 m) : testL1 (fun z => factor a (v z) * m z) := by
  intro F G hF hG
  simp only [mul_assoc]
  have h := hi F G hF hG
  have ht : Continuous (fun z => factor a (v z)) := by unfold factor; fun_prop
  apply h.norm.mono' (ht.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg (m z * wignerPhase F G z)) (factor_norm ha (v z))

theorem testBound_factor {v : PhaseX d → Vec d} (hv : Continuous v) (ha : 0 < a)
    (U : Vec d → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)
    (hU : ∀ t F, IsSchwartzWave F → IsSchwartzWave (U t F))
    (hw : ∀ t F G z, wignerPhase (U t F) (U (-t) G) z =
        phaseCharacter t (v z)*wignerPhase F G z)
    (hi : testL1 m) (h : testBound m C) : testBound (fun z => factor a (v z)*m z) C := by
  intro F G hF hG
  unfold weightedForm
  simp only [mul_assoc]
  apply contract_phase ha hv (hi F G hF hG)
  intro t
  have ht := h _ _ (hU t F hF) (hU (-t) G hG)
  simp only [weightedForm,hw,LinearIsometryEquiv.norm_map] at ht
  simpa only [mul_left_comm (m _),mul_assoc] using ht

theorem remove_damping (hb : 0 < b) (hσ : 0 < σ) (hi : testL1 m) (h : testBound m C) :
    testBound (fun z => exp (-(σ:ℂ) * shearS b z) * m z) C := by
  have hp : Continuous (pCoord (d:=d)) := by unfold pCoord; fun_prop
  have hq : Continuous (qCoord (d:=d)) := by unfold qCoord; fun_prop
  have hu := testBound_factor hp (mul_pos hσ hb) posUnit
    (fun t F ht => ht.position t) (fun t F G z => wigner_opposite t F G _ _) hi h
  have hv := testBound_factor hq hσ qModulation
    (fun t F ht => qModulation_test t ht) (fun t F G z => wigner_opposite_q t F G _ _)
      (testL1_factor hp (mul_pos hσ hb) hi) hu
  convert hv using 1
  funext z
  rw [← mul_assoc,factor,factor,← exp_add]
  congr 2
  unfold shearS pCoord qCoord
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,ofReal_add,ofReal_mul,ofReal_sum,ofReal_pow]
  ring

#print axioms remove_damping
end Flandrin.ShearVacuum
