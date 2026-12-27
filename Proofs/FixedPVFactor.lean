module
public import FixedPV

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Set Real

theorem wave_truncation {ε U : ℝ} (he : 0 < ε) (hu : ε ≤ U) (s : ℝ) :
    (∫ t in {t : ℝ | ε ≤ |t| ∧ |t| ≤ U}, wave s t) =
      2 * Complex.I * ↑(integral (U*s)-integral (ε*s)) := by
  have e : {t : ℝ | ε ≤ |t| ∧ |t| ≤ U} = Icc ε U ∪ Icc (-U) (-ε) := by
    ext t
    simp only [mem_ofPred_eq,mem_union,mem_Icc,abs_le,le_abs]
    constructor
    · rintro ⟨h,hl,hr⟩
      rcases h with h|h
      · left; exact ⟨h,hr⟩
      · right; exact ⟨hl,by linarith⟩
    · rintro (⟨hl,hr⟩|⟨hl,hr⟩)
      · exact ⟨Or.inl hl,by linarith,hr⟩
      · exact ⟨Or.inr (by linarith),hl,by linarith⟩
  have dis : Disjoint (Icc ε U) (Icc (-U) (-ε)) := by
    rw [Set.disjoint_left]
    exact fun t ht ht' => (not_lt.mpr (ht.1.trans ht'.2)) (by linarith)
  have hi {a b : ℝ} (hn : ∀ x ∈ Icc a b, x ≠ 0) : IntegrableOn (wave s) (Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    unfold wave
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx =>
      Complex.ofReal_ne_zero.mpr (hn x hx))
  rw [e,setIntegral_union dis measurableSet_Icc
    (hi (fun _ hx => (he.trans_le hx.1).ne'))
    (hi (fun _ hx => (hx.2.trans_lt (neg_neg_of_pos he)).ne)),
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le hu,←intervalIntegral.integral_of_le (neg_le_neg hu)]
  exact wave_intervals he hu s

def weight : ℂ := (2 * (π:ℂ) * Complex.I)⁻¹

theorem step_formula {ε U : ℝ} (he : 0 < ε) (hu : ε ≤ U) (s : ℝ) :
    (step ε U s:ℂ) = 1/2 + weight *
      ∫ t in {t : ℝ | ε ≤ |t| ∧ |t| ≤ U}, Complex.exp (↑(s*t) * Complex.I) / t := by
  rw [show (∫ t in {t : ℝ | ε ≤ |t| ∧ |t| ≤ U}, Complex.exp (↑(s*t) * Complex.I) / t)
    = _ from wave_truncation he hu s]
  unfold step weight
  push_cast
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp [Complex.I_ne_zero]

#print axioms wave_truncation
#print axioms step_formula
end Flandrin.FixedCount.Dirichlet
