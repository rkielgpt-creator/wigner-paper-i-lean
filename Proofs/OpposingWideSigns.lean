module
public import OpposingWideChart

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set Flandrin.OpposingCutoff.Small
open scoped Real

theorem integral_two_bands {F : ℝ × ℝ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hw : Window F) (hb : ∀ {l u : ℝ}, Band l u →
      ‖∫ p in Icc (3/8:ℝ) 3 ×ˢ Icc l u, F p‖ ≤ D) :
    ‖∫ p, F p‖ ≤ 2*D := by
  by_cases hi : Integrable F
  swap
  · rw [integral_undef hi,norm_zero]; positivity
  let S := Icc (3/8:ℝ) 3 ×ˢ Icc (3/8:ℝ) 3
  let T := Icc (3/8:ℝ) 3 ×ˢ Icc (-3:ℝ) (-(3/8))
  have hd : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    linarith only [hp.2.1,hp'.2.2]
  have hz (p) (hp : p ∉ S ∪ T) : F p = 0 := by
    by_contra hn
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hw p hn
    have ht : p.1 ∈ Icc (3/8:ℝ) 3 := ⟨by linarith,by linarith⟩
    apply hp
    rcases le_total 0 p.2 with h|h
    · rw [abs_of_nonneg h] at h₃ h₄
      exact Or.inl ⟨ht,by constructor <;> linarith⟩
    · rw [abs_of_nonpos h] at h₃ h₄
      exact Or.inr ⟨ht,by constructor <;> linarith⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_union hd (measurableSet_Icc.prod measurableSet_Icc) hi.integrableOn hi.integrableOn,
    two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb band_plus) (hb band_minus))

#print axioms integral_two_bands
end Wigner.Opposing.Tube.Wide
