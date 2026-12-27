module
public import ShearVacuumMajorant
@[expose] public section
/-! Uniform operator bound for the exterior contribution in the same
frequency variables used to prove the two-step inversion identity. -/
noncomputable section
namespace Flandrin.InverseCutoff
open Complex MeasureTheory Shear
open scoped Real
variable {ε σ δ κ : ℝ} {d : ℕ}

def exteriorSet (ε δ κ : ℝ) : Set (ℝ × ℝ) :=
  {p | exterior (paperB ε) ε δ κ (2*π*p.1) (2*π*p.2)}

def envelope (d : ℕ) (ε δ κ : ℝ) (p : ℝ × ℝ) :=
  Real.exp 1 * (exteriorWeight d ε δ κ (2*π*p.1) * exteriorWeight d ε δ κ (2*π*p.2))

theorem envelope_integrable (d : ℕ) (ε δ κ : ℝ) :
    Integrable (envelope d ε δ κ) volume := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hp := exteriorWeight_integrable d ε δ κ
  have hi := hp.mul_prod hp
  rw [← Measure.volume_eq_prod] at hi
  exact (hi.comp_smul (by positivity : 2*π ≠ 0)).const_mul (Real.exp 1)

theorem exterior_pointwise (hd : 1 ≤ d) (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ)
    (hσ : 0 < σ) {R : ℝ} (hR : σ*R = 1) {p : ℝ × ℝ} (hp : p ∈ exteriorSet ε δ κ) :
    ‖uncutXYOperator (d:=d) ε R hσ p‖ ≤ envelope d ε δ κ p := by
  have he := exterior_majorant hd (paperB_ge_one ε) hε hδ hκ hσ (x:=2*π*p.1) (y:=2*π*p.2) hp
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le)
  simp only [uncutXYOperator,uncutXYWeight,norm_smul,norm_mul,uncutStepWeight_norm,
    norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),angularChange_apply,hR,
    dampedShear_exact,ShearVacuum.weyl_norm,dampFreq_re,mul_inv,mul_add (2*π) p.1 p.2,
    show 2*π*ε*(p.1-p.2) = ε*(2*π*p.1-2*π*p.2) by ring]
  exact le_of_eq (by ring)

theorem uniform_exterior (hd : 1 ≤ d) (hε : 0 < ε) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ R : ℝ} (hσ : 0 < σ), σ*R = 1 →
      ∀ m : ℝ × ℝ → ℂ, Measurable m → (∀ p, ‖m p‖ ≤ 1) →
      (∀ p, m p ≠ 0 → p ∈ exteriorSet ε δ κ) →
      Integrable (fun p => m p • uncutXYOperator (d:=d) ε R hσ p) volume ∧
      ‖∫ p, m p • uncutXYOperator (d:=d) ε R hσ p‖ ≤ C := by
  have hn (p) : 0 ≤ envelope d ε δ κ p := by unfold envelope exteriorWeight; positivity
  have hi := envelope_integrable d ε δ κ
  refine ⟨∫ p, envelope d ε δ κ p,integral_nonneg hn,?_⟩
  intro σ R hσ hR m hm hM he
  have hmaj : ∀ᵐ p ∂volume, ‖m p • uncutXYOperator (d:=d) ε R hσ p‖ ≤ envelope d ε δ κ p := by
    filter_upwards with p
    by_cases hp : m p = 0
    · rw [hp,norm_smul,norm_zero,zero_mul]
      exact hn p
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hM p)).trans
        (exterior_pointwise hd hε hδ hκ hσ hR (he p hp))
  exact ⟨hi.mono' (hm.aestronglyMeasurable.smul
    (uncutXYOperator_continuous (d:=d) ε R hσ).aestronglyMeasurable) hmaj,
    norm_integral_le_of_norm_le hi hmaj⟩

#print axioms dampedShear_exact
#print axioms uniform_exterior
end Flandrin.InverseCutoff
