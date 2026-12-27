module
public import ShearVacuumExteriorBound
@[expose] public section
/-! Exterior estimate in the angular variables of the inversion formula. -/
noncomputable section
namespace Flandrin.InverseCutoff
open Complex MeasureTheory Shear
open scoped Real
variable {ε σ δ κ : ℝ} {d : ℕ}

def angularExterior (ε δ κ : ℝ) (p : ℝ × ℝ) : Prop :=
  κ ≤ |(p.1 + p.2/ε)/2| ∧ κ ≤ |(p.1 - p.2/ε)/2| ∧
    δ ≤ abs (|p.2| - tubeCenter (paperB ε) p.1)

theorem angularExterior_change (hε : 0 < ε) (p) :
    angularExterior ε δ κ (angularChange ε p) ↔ p ∈ exteriorSet ε δ κ := by
  unfold angularExterior exteriorSet exterior
  simp only [angularChange_apply, Set.mem_ofPred_eq]
  rw [show (2*π*(p.1+p.2)+2*π*ε*(p.1-p.2)/ε)/2 = 2*π*p.1 by field_simp; ring,
      show (2*π*(p.1+p.2)-2*π*ε*(p.1-p.2)/ε)/2 = 2*π*p.2 by field_simp; ring,
      show 2*π*ε*(p.1-p.2) = ε*(2*π*p.1-2*π*p.2) by ring, mul_add]

theorem uniform_angular_exterior (hd : 1 ≤ d) (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ R : ℝ} (hσ : 0 < σ), σ*R = 1 →
      ∀ m : ℝ × ℝ → ℂ, Measurable m → (∀ p, ‖m p‖ ≤ 1) →
      (∀ p, m p ≠ 0 → angularExterior ε δ κ p) →
      Integrable (fun p => m p • angularUncutOperator (d:=d) ε R hσ p) volume ∧
      (∫ p, ‖m p • angularUncutOperator (d:=d) ε R hσ p‖) ≤ C ∧
      ‖∫ p, m p • angularUncutOperator (d:=d) ε R hσ p‖ ≤ C := by
  have hi := envelope_integrable d ε δ κ
  have hn (p) : 0 ≤ envelope d ε δ κ p := by unfold envelope exteriorWeight; positivity
  let c : ℝ := 4*ε^2*(8*π^2*ε)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(∫ p, envelope d ε δ κ p)/c,div_nonneg (integral_nonneg hn) hc.le,?_⟩
  intro σ R hσ hR m hm hM he
  let f := fun p => m p • angularUncutOperator (d:=d) ε R hσ p
  have hf : Integrable f volume := by
    apply (angularUncutOperator_integrable (d:=d) hd hε R hσ).norm.mono'
    · exact hm.aestronglyMeasurable.smul
        (angularUncutOperator_continuous (d:=d) hε R hσ).aestronglyMeasurable
    · filter_upwards with p
      unfold f
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hM p)
  have h : (∫ p, 4*ε^2*‖f (angularChange ε p)‖) ≤ ∫ p, envelope d ε δ κ p := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ (fun p => by positivity)
    · exact hi
    filter_upwards with p
    have hp : ‖uncutXYOperator (d:=d) ε R hσ p‖ =
        4*ε^2*‖angularUncutOperator (d:=d) ε R hσ (angularChange ε p)‖ := by
      rw [uncutXYOperator_eq_angular hε, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    unfold f
    rw [norm_smul,mul_left_comm,← hp]
    by_cases h0 : m (angularChange ε p) = 0
    · rw [h0,norm_zero,zero_mul]
      exact hn p
    exact (mul_le_of_le_one_left (norm_nonneg _) (hM _)).trans
      (exterior_pointwise hd hε hδ hκ hσ hR ((angularExterior_change hε p).mp (he _ h0)))
  have ha : Measurable (angularChange ε) := (angularChange ε).continuous_of_finiteDimensional.measurable
  have hm' : StronglyMeasurable (fun p => ‖f p‖) :=
    (hm.stronglyMeasurable.smul (angularUncutOperator_continuous (d:=d) hε R hσ).stronglyMeasurable).norm
  rw [integral_const_mul, ← integral_map_of_stronglyMeasurable ha hm',angularChange_map hε,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity), smul_eq_mul,← mul_assoc] at h
  have hbound := (le_div_iff₀' hc).mpr h
  exact ⟨hf,hbound,(norm_integral_le_integral_norm f).trans hbound⟩

#print axioms uniform_angular_exterior
end Flandrin.InverseCutoff
