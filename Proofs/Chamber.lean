module
public import ExpAlt
public import Law
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace Flandrin
open MeasureTheory Set Matrix Finset
open scoped BigOperators ENNReal
noncomputable section
def orthant (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))
def chamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}
theorem measurable_chamber (n : ℕ) : MeasurableSet (chamber n) := by
  have he : chamber n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {x : Fin n → ℝ | x i < x j} := by
    ext z; simp [chamber,StrictMono]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

set_option maxHeartbeats 800000 in
theorem det_integrable {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    Integrable (fun x => (eAlt a x).det) (orthant n) := by
  simp_rw [Matrix.det_apply]
  apply integrable_finsetSum
  intro σ _
  have hi : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-(a (σ i) * x i))) (orthant n) := by
    let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
    have H (i : Fin n) : Integrable (fun z : ℝ => Real.exp (-(a (σ i)*z))) μ := by
      simpa only [μ, IntegrableOn, neg_mul] using integrableOn_exp_mul_Ioi (a := -(a (σ i))) (neg_lt_zero.mpr (ha _)) 0
    exact Integrable.fintype_prod (μ:=fun _ : Fin n => μ) (f:=fun i (u:ℝ) => Real.exp (-(a (σ i)*u))) H
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh
  · simpa [hh, eAlt] using hi
  · simpa [hh, eAlt] using hi.neg

/-- A bounded observable remains bounded by one under the signed normalized, ordered
exponential determinant. This uses the actual integral; there is no assumption that
the determinant has a fixed sign, or that a positive probability has been supplied.
At zero denominator the Lean expression is zero; applications need nonvanishing. -/
theorem ordered_observable_le_one {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (f : (Fin n → ℝ) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∫ x in chamber n, f x * (eAlt a x).det ∂orthant n) /
      (∫ x in chamber n, (eAlt a x).det ∂orthant n)| ≤ 1 := by
  let d (x : Fin n → ℝ) := (eAlt a x).det
  let μ := (orthant n).restrict (chamber n)
  have hi : Integrable d μ := (det_integrable a ha).integrableOn
  have hp : (∀ᵐ x ∂μ, 0 ≤ d x) ∨ (∀ᵐ x ∂μ, d x ≤ 0) := by
    by_cases hex : ∃ x ∈ chamber n, 0 < d x
    · obtain ⟨u,hu,hdu⟩ := hex
      left
      filter_upwards [ae_restrict_mem (μ:=orthant n) (measurable_chamber n)] with x hx
      exact nonneg_of_mul_nonneg_right (real_exp_chamber a u x (fun i => (ha i).le) hu hx) hdu
    · right
      filter_upwards [ae_restrict_mem (μ:=orthant n) (measurable_chamber n)] with x hx
      exact le_of_not_gt (fun h => hex ⟨x,hx,h⟩)
  have eqAbs : (∫ x, |d x| ∂μ) = |∫ x, d x ∂μ| := by
    rcases hp with hp | hp
    · rw [abs_of_nonneg (integral_nonneg_of_ae hp)]
      apply integral_congr_ae
      filter_upwards [hp] with x hx using abs_of_nonneg hx
    · rw [abs_of_nonpos (integral_nonpos_of_ae hp), ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hp] with x hx using abs_of_nonpos hx
  change |(∫ x, f x * d x ∂μ)/(∫ x, d x ∂μ)| ≤ 1
  rw [abs_div]
  by_cases hz : (∫ x, d x ∂μ) = 0
  · simp [hz]
  apply (div_le_one (abs_pos.mpr hz)).mpr
  rw [← eqAbs]
  rw [← Real.norm_eq_abs (∫ x, f x * d x ∂μ)]
  apply norm_integral_le_of_norm_le (f:=fun x => f x*d x) hi.abs
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (hf x) (abs_nonneg (d x))

/-- Specialization to the actual parity insertion. -/
theorem ordered_parity_le_one {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (t : ℝ) :
    |(∫ x in chamber n, (∏ j, orient t (x j)) * (eAlt a x).det ∂orthant n) /
      (∫ x in chamber n, (eAlt a x).det ∂orthant n)| ≤ 1 := by
  apply ordered_observable_le_one a ha
  intro x
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun j _ => abs_nonneg _)
  intro j _
  unfold orient
  split_ifs <;> norm_num
#print axioms ordered_observable_le_one
#print axioms ordered_parity_le_one
end
end Flandrin
