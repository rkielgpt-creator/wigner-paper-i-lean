module
public import SupplementLineCollar

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace H] in
/-- The dyadic scale cancels the inverse scale in a first-order amplitude
remainder. The remaining interval has length four times the scale. -/
theorem paper_line_remainder_piece (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ → G)
    {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (B : ℝ → ℂ)
    (hB : ∀ t : ℝ, |t| ≤ 2*r → ‖B t‖ ≤ D*|t|)
    {J : ℕ → ℝ} (i : ℕ) (ψ : ℕ → ℝ → ℂ) (hψ : PaperDyadicBumpDot J (ψ i))
    (a : ℝ) (v : H) :
    ‖representationIntegralDot volume π g
      (generalLineProfileDot r {i} ψ a B) v‖ ≤
        scale r i * (8 * D * paperDyadicBudgetDot J * ‖v‖) := by
  let δ := scale r i
  have hδ : 0 < δ := scale_pos hr i
  have hδr : δ ≤ r := scale_le hr.le i
  let T := Icc (-(2*δ)) (2*δ)
  let F := fun t : ℝ => generalLineProfileDot r {i} ψ a B t • π (g t) v
  have hoff (t : ℝ) (ht : t ∉ T) : F t = 0 := by
    have hz : ψ i (t/δ) = 0 := by
      apply hψ.annulus
      intro h
      have hh := h.2
      rw [abs_div,abs_of_pos hδ] at hh
      exact ht (abs_le.mp ((div_le_iff₀ hδ).mp hh))
    simp [F,generalLineProfileDot,← show δ = scale r i from rfl,hz]
  have hon (t : ℝ) (ht : t ∈ T) :
      ‖F t‖ ≤ 2 * D * paperDyadicBudgetDot J * ‖v‖ := by
    have ht' : |t| ≤ 2*δ := abs_le.mpr ht
    have hb := (hB t (ht'.trans (by linarith))).trans (mul_le_mul_of_nonneg_left ht' hD)
    have hbb : ‖B t‖ * δ⁻¹ ≤ 2*D := by
      rw [← div_eq_mul_inv,div_le_iff₀ hδ]
      linarith
    have hδ' := scale_pos hr i
    simp only [F,norm_smul, generalLineProfileDot, Finset.sum_singleton, norm_mul,
      shiftCharacter_norm_dot,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hδ', LinearIsometryEquiv.norm_map]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hbb (hψ.localBump.bound _) (norm_nonneg _) (by positivity)) (norm_nonneg _)
  change ‖∫ t, F t‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  apply (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) hon).trans
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  dsimp [δ]
  exact le_of_eq (by ring)

#print axioms paper_line_remainder_piece

end Wigner.SupplementPV
