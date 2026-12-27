module
public import CarrierCrossRate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Inverse estimate in the amplification argument (Paper I, Lemma 3.6)

We divide each cofactor by the full determinant. The cofactor has one
fewer factor in every Leibniz term. A fixed loss in the exponent absorbs
the number of permutations, including when the minor is empty.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Matrix Filter Real
open scoped Topology

private theorem minor_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {R : ℝ}
    (hR : ∀ i j, ‖A i j‖ ≤ R) :
    ‖A.det‖ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * R ^ n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hs (σ : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [norm_mul, hs, one_mul, norm_prod]
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun σ (_ : σ ∈
    (Finset.univ : Finset (Equiv.Perm (Fin n)))) =>
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (A (σ i) i))
      (fun i _ => hR (σ i) i)))

theorem cofactor_inverse_bound {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    {R : ℝ} (hR : ∀ i j, ‖A i j‖ ≤ R) (i j : Fin (n+1)) :
    ‖A⁻¹ i j‖ ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * R ^ n) / ‖A.det‖ := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, norm_mul,
    norm_inv, adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (minor_bound _ (fun p q => hR (j.succAbove p)
    (i.succAbove q))) (by positivity)

variable {α : Type*} {l : Filter α} {τ : α → ℝ}

theorem eventually_carrier_norm_le {g : α → ℂ} {a b : ℝ}
    (hτ : Tendsto τ l atTop)
    (h : Tendsto (fun t => (τ t)⁻¹ * log ‖g t‖) l (𝓝 a)) (hab : a < b) :
    ∀ᶠ t in l, ‖g t‖ ≤ exp (b * τ t) := by
  filter_upwards [hτ.eventually (eventually_gt_atTop 0), h.eventually_lt_const hab] with t ht he
  rcases eq_or_ne (g t) 0 with hg | hg
  · rw [hg, norm_zero]; exact (Real.exp_pos _).le
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hg)).mp
  rw [inv_mul_lt_iff₀ ht, mul_comm] at he
  exact he.le

theorem carrier_exp_domination {a b : ℝ} (d : ℝ) (hτ : Tendsto τ l atTop)
    (hab : a < b) : ∀ᶠ t in l, d * exp (a * τ t) < exp (b * τ t) := by
  have h := (Real.tendsto_exp_atTop.comp
    (hτ.const_mul_atTop (sub_pos.mpr hab))).eventually (eventually_gt_atTop d)
  filter_upwards [h] with t ht
  change d < exp ((b - a) * τ t) at ht
  rwa [sub_mul, Real.exp_sub, lt_div_iff₀ (exp_pos _)] at ht

/-- The inverse of an (n+1)-by-(n+1) matrix is exponentially small entrywise
whenever the determinant rate exceeds the rate of its minors. -/
theorem eventually_carrier_inverse {n : ℕ}
    {C : α → Matrix (Fin (n+1)) (Fin (n+1)) ℂ} {d b c : ℝ}
    (hτ : Tendsto τ l atTop)
    (hd : Tendsto (fun t => (τ t)⁻¹ * log ‖(C t).det‖) l (𝓝 d))
    (hne : ∀ᶠ t in l, (C t).det ≠ 0)
    (hB : ∀ᶠ t in l, ∀ i j, ‖C t i j‖ ≤ exp (b * τ t))
    (hgap : (n : ℝ) * b + c < d) :
    ∀ᶠ t in l, ∀ i j, ‖(C t)⁻¹ i j‖ ≤ (exp (c * τ t))⁻¹ := by
  obtain ⟨r, hr, hrd⟩ := exists_between hgap
  filter_upwards [carrier_exp_domination (Fintype.card (Equiv.Perm (Fin n))) hτ hr,
    hτ.eventually (eventually_gt_atTop 0), hd.eventually_const_lt hrd, hne, hB]
    with t he ht hl hn hM
  have hpos := norm_pos_iff.mpr hn
  have hlow : exp (r * τ t) ≤ ‖(C t).det‖ := by
    apply (Real.le_log_iff_exp_le hpos).mp
    rw [lt_inv_mul_iff₀ ht, mul_comm] at hl
    exact hl.le
  intro i j
  refine (cofactor_inverse_bound (C t) hM i j).trans ?_
  rw [div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  rw [add_mul, Real.exp_add, mul_assoc (n : ℝ), Real.exp_natCast_mul, ← mul_assoc] at he
  exact he.le.trans hlow

#print axioms cofactor_inverse_bound
#print axioms eventually_carrier_inverse
end Wigner.NegativeCorrection
