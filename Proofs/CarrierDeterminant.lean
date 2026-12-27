module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# The dominant permutation in the carrier cross determinant

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I, `unbounded.tex`
lines 365–378 (ub:amplify). A unique maximizer of the limiting assignment
costs suffices. The complex determinant divided by the signed winning term
tends to one, so even varying complex phases cannot remove the leading rate.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real Filter Topology Matrix Equiv

variable {α ι : Type*} {l : Filter α} {τ : α → ℝ}

/-- Strictly lower normalized log rate forces a vanishing complex ratio. -/
theorem tendsto_carrier_ratio_of_rate_lt {f g : α → ℂ} {u v : ℝ}
    (hτ : Tendsto τ l atTop) (hf : ∀ᶠ t in l, f t ≠ 0) (hg : ∀ᶠ t in l, g t ≠ 0)
    (hu : Tendsto (fun t => (τ t)⁻¹ * log ‖f t‖) l (𝓝 u))
    (hv : Tendsto (fun t => (τ t)⁻¹ * log ‖g t‖) l (𝓝 v)) (hlt : u < v) :
    Tendsto (fun t => f t / g t) l (𝓝 0) := by
  have hlog : Tendsto (fun t => log ‖f t / g t‖) l atBot := by
    refine ((hu.sub hv).neg_mul_atTop (sub_neg.mpr hlt) hτ).congr' ?_
    filter_upwards [hf, hg, hτ.eventually (eventually_gt_atTop 0)] with t hft hgt ht
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hft) (norm_ne_zero_iff.mpr hgt)]
    field_simp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ((Real.tendsto_exp_atBot.comp hlog).congr' ?_)
  filter_upwards [hf, hg] with t hft hgt
  exact Real.exp_log (norm_pos_iff.mpr (div_ne_zero hft hgt))

variable [Fintype ι] [DecidableEq ι]
variable {C : α → Matrix ι ι ℂ} {D : ι → ι → ℝ}

/-- Signed term in the row-indexed Leibniz formula. -/
def carrierDetTerm (M : Matrix ι ι ℂ) (σ : Perm ι) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i)

private theorem norm_carrierDetTerm (M : Matrix ι ι ℂ) (σ : Perm ι) :
    ‖carrierDetTerm M σ‖ = ∏ i, ‖M i (σ i)‖ := by
  have hs : ‖((Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [carrierDetTerm, norm_mul, hs, one_mul, norm_prod]

private theorem eventually_carrierDetTerm_ne_zero
    (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0) (σ : Perm ι) :
    ∀ᶠ t in l, carrierDetTerm (C t) σ ≠ 0 := by
  filter_upwards [hne] with t ht
  rw [← norm_ne_zero_iff, norm_carrierDetTerm, Finset.prod_ne_zero_iff]
  exact fun i _ => norm_ne_zero_iff.mpr (ht i (σ i))

private theorem tendsto_carrierDetTerm_rate
    (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0)
    (hD : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (D i j)))
    (σ : Perm ι) :
    Tendsto (fun t => (τ t)⁻¹ * log ‖carrierDetTerm (C t) σ‖) l
      (𝓝 (∑ i, D i (σ i))) := by
  refine (tendsto_finsetSum Finset.univ fun i _ => hD i (σ i)).congr' ?_
  filter_upwards [hne] with t ht
  rw [norm_carrierDetTerm, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (ht i (σ i))),
    Finset.mul_sum]

/-- Normalize by the signed maximizing term. Every other permutation gives
a vanishing ratio, and the number of terms is fixed. -/
theorem tendsto_carrier_det_ratio
    (hτ : Tendsto τ l atTop) (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0)
    (hD : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (D i j)))
    (ρ : Perm ι) (hρ : ∀ σ : Perm ι, σ ≠ ρ → ∑ i, D i (σ i) < ∑ i, D i (ρ i)) :
    Tendsto (fun t => (C t).det / carrierDetTerm (C t) ρ) l (𝓝 1) := by
  have hterm (σ : Perm ι) :
      Tendsto (fun t => carrierDetTerm (C t) σ / carrierDetTerm (C t) ρ) l
        (𝓝 (if σ = ρ then 1 else 0)) := by
    by_cases h : σ = ρ
    · rw [ite_eq_left h, h]
      exact tendsto_const_nhds.congr'
        ((eventually_carrierDetTerm_ne_zero hne ρ).mono fun _ ht => (div_self ht).symm)
    · rw [ite_eq_right h]
      exact tendsto_carrier_ratio_of_rate_lt hτ
        (eventually_carrierDetTerm_ne_zero hne σ) (eventually_carrierDetTerm_ne_zero hne ρ)
        (tendsto_carrierDetTerm_rate hne hD σ) (tendsto_carrierDetTerm_rate hne hD ρ) (hρ σ h)
  have hs := tendsto_finsetSum Finset.univ fun σ _ => hterm σ
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hs
  refine hs.congr fun t => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [div_eq_mul_inv, Finset.sum_mul, carrierDetTerm, Matrix.transpose_apply]

/-- In particular the determinant is eventually nonzero. This also rules
out any effect of the convention `Real.log 0 = 0` on its rate. -/
theorem eventually_carrier_det_ne_zero
    (hτ : Tendsto τ l atTop) (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0)
    (hD : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (D i j)))
    (ρ : Perm ι) (hρ : ∀ σ : Perm ι, σ ≠ ρ → ∑ i, D i (σ i) < ∑ i, D i (ρ i)) :
    ∀ᶠ t in l, (C t).det ≠ 0 := by
  filter_upwards [(tendsto_carrier_det_ratio hτ hne hD ρ hρ).eventually_ne one_ne_zero]
    with t ht h
  exact ht (by rw [h, zero_div])

/-- The determinant rate is exactly the unique maximum assignment cost. -/
theorem tendsto_carrier_det_rate
    (hτ : Tendsto τ l atTop) (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0)
    (hD : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (D i j)))
    (ρ : Perm ι) (hρ : ∀ σ : Perm ι, σ ≠ ρ → ∑ i, D i (σ i) < ∑ i, D i (ρ i)) :
    Tendsto (fun t => (τ t)⁻¹ * log ‖(C t).det‖) l (𝓝 (∑ i, D i (ρ i))) := by
  have hq := (tendsto_carrier_det_ratio hτ hne hD ρ hρ).norm.log
    (norm_ne_zero_iff.mpr one_ne_zero)
  have h := (hτ.inv_tendsto_atTop.mul hq).add (tendsto_carrierDetTerm_rate hne hD ρ)
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_carrier_det_ne_zero hτ hne hD ρ hρ,
    eventually_carrierDetTerm_ne_zero hne ρ] with t hd ht
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr ht),
    Pi.inv_apply, mul_sub, sub_add_cancel]

/-- The lower bound in the amplification lemma for a cross block of size
`Fintype.card ι`. -/
theorem liminf_carrier_det_rate [l.NeBot] {b η : ℝ}
    (hτ : Tendsto τ l atTop) (hne : ∀ᶠ t in l, ∀ i j, C t i j ≠ 0)
    (hD : ∀ i j, Tendsto (fun t => (τ t)⁻¹ * log ‖C t i j‖) l (𝓝 (D i j)))
    (ρ : Perm ι) (hρ : ∀ σ : Perm ι, σ ≠ ρ → ∑ i, D i (σ i) < ∑ i, D i (ρ i))
    (hb : ∀ i j, b - η ≤ D i j) :
    (Fintype.card ι : ℝ) * (b - η) ≤ liminf (fun t => (τ t)⁻¹ * log ‖(C t).det‖) l := by
  rw [(tendsto_carrier_det_rate hτ hne hD ρ hρ).liminf_eq]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i (ρ i))

#print axioms tendsto_carrier_ratio_of_rate_lt
#print axioms tendsto_carrier_det_ratio
#print axioms eventually_carrier_det_ne_zero
#print axioms tendsto_carrier_det_rate
#print axioms liminf_carrier_det_rate
end Wigner.NegativeCorrection
