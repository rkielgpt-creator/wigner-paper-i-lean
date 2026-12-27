module
public import OpposingRadialDensity

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

theorem compactPositiveTests_bound {C : ℝ} (hC : 0 ≤ C)
    (P : positiveEnergy →L[ℂ] positiveEnergy)
    (h : ∀ v ∈ compactPositiveTests, ∀ f ∈ compactPositiveTests,
      ‖⟪v,P f⟫_ℂ‖ ≤ C * (‖v‖ * ‖f‖)) : ‖P‖ ≤ C := by
  have hd : DenseRange (fun v : compactPositiveTests => (v : positiveEnergy)) := by
    exact compactPositiveTests_dense.mono (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  have H (v f : positiveEnergy) : ‖⟪v,P f⟫_ℂ‖ ≤ C * (‖v‖ * ‖f‖) := by
    revert f
    refine hd.induction_on (p:=fun v => ∀ f, ‖⟪v,P f⟫_ℂ‖ ≤ C * (‖v‖ * ‖f‖)) v ?_ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun f => isClosed_le (by fun_prop) (by fun_prop)
    intro w f
    exact hd.induction_on (p:=fun f => ‖⟪(w:positiveEnergy),P f⟫_ℂ‖ ≤
      C * (‖(w:positiveEnergy)‖ * ‖f‖)) f (isClosed_le (by fun_prop) (by fun_prop))
      (fun y => h w w.property y y.property)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  by_cases h0 : P f = 0
  · rw [h0,norm_zero]
    positivity
  have hp := H (P f) f
  have hr : ‖⟪P f,P f⟫_ℂ‖ = ‖P f‖^2 := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
  rw [hr,pow_two,mul_left_comm C] at hp
  exact le_of_mul_le_mul_left hp (norm_pos_iff.mpr h0)

def fullRadial (P : positiveEnergy →L[ℂ] positiveEnergy) : Operator ℝ :=
  positiveEnergy.subtypeL.comp (P.comp energyCut)

theorem fullRadial_norm (P : positiveEnergy →L[ℂ] positiveEnergy) : ‖fullRadial P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x => ?_
  change ‖P (energyCut x)‖ ≤ _
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((energyCut.le_of_opNorm_le energyCut_norm x).trans_eq (one_mul _)) (norm_nonneg P))

theorem fullRadial_apply (P : positiveEnergy →L[ℂ] positiveEnergy) (f : positiveEnergy) :
    fullRadial P (f:Data ℝ) = (P f:Data ℝ) := by
  have he : energyCut (f:Data ℝ) = f := Subtype.ext ((positiveEnergy_mem _).mp f.property)
  change (P (energyCut (f:Data ℝ)) : Data ℝ) = _
  rw [he]

#print axioms compactPositiveTests_bound
#print axioms fullRadial_norm
#print axioms fullRadial_apply
end Wigner.Opposing.Tube
