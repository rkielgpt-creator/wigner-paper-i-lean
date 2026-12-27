module
public import Anti

@[expose] public section
namespace Flandrin
open Set Matrix MeasureTheory
open scoped BigOperators
noncomputable section
theorem vSign_meas {n : ℕ} : Measurable (vSign (n:=n)) := by
  have h : Continuous (fun x : Fin n → ℝ => (vandermonde x).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply i).pow _
  exact h.measurable.div h.abs.measurable
theorem vSign_bound {n : ℕ} (x : Fin n → ℝ) : |vSign x| ≤ 1 := by
  by_cases h : (vandermonde x).det = 0
  · simp [vSign,h]
  · simp [vSign,abs_div,(abs_pos.mpr h).ne']
/-- All independent exponential clocks, literal full-orthant density and
permutation-invariant observable. Ratio of oriented expectations bounded by one.
Neither a normalized positive law nor the Cauchy evaluation is assumed. -/
theorem independent_signed_observable {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (f : (Fin n → ℝ) → ℝ) (hm : Measurable f) (hb : ∀ x, |f x|≤1)
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x) :
    |(∫ x, (f x*vSign x)*baseKernel a x ∂orthant n) /
     (∫ x, vSign x * baseKernel a x ∂orthant n)| ≤ 1 := by
  let g (x : Fin n → ℝ) := vSign x * (eAlt a x).det
  have hi : Integrable g (orthant n) := (det_integrable a ha).bdd_mul vSign_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using vSign_bound x)
  have hsign : (∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0) := by
    by_cases h : ∃ x, 0 < g x
    · obtain ⟨u,hu⟩ := h
      exact Or.inl fun x => nonneg_of_mul_nonneg_right (signed_det_two_points a u x (fun i => (ha i).le)) hu
    · exact Or.inr fun x => le_of_not_gt (fun h' => h ⟨x,h'⟩)
  have hab : (∫ x, |g x| ∂orthant n) = |∫ x, g x ∂orthant n| := by
    rcases hsign with h|h
    · simp_rw [abs_of_nonneg (h _)]
      exact (abs_of_nonneg (integral_nonneg h)).symm
    · simp_rw [abs_of_nonpos (h _)]
      rw [integral_neg,abs_of_nonpos (integral_nonpos h)]
  have he : |∫ x, (f x*vSign x)*(eAlt a x).det ∂orthant n| ≤ |∫ x,g x ∂orthant n| := by
    rw [←hab,← Real.norm_eq_abs (∫ x, _ ∂orthant n)]
    apply norm_integral_le_of_norm_le hi.abs
    filter_upwards with x
    simpa only [g,mul_assoc,Real.norm_eq_abs,abs_mul,one_mul] using
      mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (g x))
  have Hf := orthant_antisym a ha (fun x => f x*vSign x) (hm.mul vSign_meas) 1
    (fun x => by rw [abs_mul]; exact mul_le_one₀ (hb x) (abs_nonneg _) (vSign_bound x))
    (fun σ x => by rw [hsym,vSign_perm]; ring)
  have Hs := orthant_antisym a ha vSign vSign_meas 1 vSign_bound vSign_perm
  dsimp only [g] at he
  rw [Hf,Hs,abs_mul,abs_mul] at he
  have hc : 0 < |(Fintype.card (Equiv.Perm (Fin n)):ℝ)| := abs_pos.mpr (by exact_mod_cast Fintype.card_pos.ne')
  have hi' := le_of_mul_le_mul_left he hc
  rw [abs_div]
  by_cases hz : (∫ x, vSign x * baseKernel a x ∂orthant n) = 0
  · simp [hz]
  · exact (div_le_one (abs_pos.mpr hz)).mpr hi'
#print axioms independent_signed_observable
end
end Flandrin
