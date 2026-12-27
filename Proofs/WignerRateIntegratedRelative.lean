module
public import WignerRateIntegratedGain
public import HermiteAllModes

@[expose] public section

/-!
Paper I, Theorem 5.6 (uniform upper bound). The actual modified tail
weight is the original exterior mass plus exp(-g/h); the positive gap
controls the factor min h 1. No replacement of the physical mass.
-/
noncomputable section
namespace Wigner.Strip.Interior
open Real MeasureTheory Filter Set Wigner.Fock

/-- Actual modified Hermite tail, i.e. the diagonal of E+exp(-g/h)I. -/
def rateTail (h g R : ℝ) (n : ℕ) : ℝ :=
  hermiteTail h n R + exp (-g/h)

theorem rateTail_nonneg (h g R : ℝ) (n : ℕ) : 0 ≤ rateTail h g R n := by
  unfold rateTail
  exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (exp_pos _).le

/-- The clipped action is bounded using exactly the old tail lower bound
and the added scalar identity, with one constant independent of h,n. -/
theorem rate_tail_lower {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S) (g : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
      c * min h 1 * exp (-clippedCost (S^2) g (n*h)/h) ≤ rateTail h g R n := by
  obtain ⟨c,hc,H⟩ := hermite_tail_global hR hRS
  refine ⟨min c 1,lt_min hc zero_lt_one,?_⟩
  intro h n hh
  unfold rateTail
  rcases le_total (cost (S^2) (n*h)) g with hle | hle
  · rw [clippedCost,min_eq_left hle]
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c 1)
        (le_min hh.le zero_le_one)) (exp_pos _).le)
      ((H h n hh).2)
  · rw [clippedCost,min_eq_right hle]
    apply le_trans _ (le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _)))
    have hp : min c 1 * min h 1 ≤ 1 := by
      simpa only [one_mul] using (mul_le_mul (min_le_right c 1) (min_le_right h 1)
        (le_min hh.le zero_le_one) (show (0:ℝ)≤1 by norm_num))
    exact mul_le_of_le_one_left (exp_pos _).le hp

private lemma rate_gap_absorb {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    min δ 1 * exp (-δ / h) ≤ min h 1 := by
  rcases le_total h 1 with h₁ | h₁
  · rw [min_eq_left h₁, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm h]
    refine (min_le_left _ _).trans ?_
    rw [← div_le_iff₀ hh]
    linarith only [Real.add_one_le_exp (δ / h)]
  · rw [min_eq_right h₁]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hh.le))).trans (min_le_right _ _)

private lemma rate_action_absorb {A B u v c h δ : ℝ} (hc : 0 < c) (hh : 0 < h) (hd : 0 < δ)
    (hu : c * min h 1 * exp (-A / h) ≤ u) (hv : c * min h 1 * exp (-B / h) ≤ v) :
    exp (-((A + B) / 2 + δ) / h) ≤ (c * min δ 1)⁻¹ * √(u * v) := by
  have hu₀ : 0 ≤ u := le_trans (by positivity) hu
  have hv₀ : 0 ≤ v := le_trans (by positivity) hv
  have hs : c * min h 1 * exp (-((A + B) / 2) / h) ≤ √(u * v) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    refine le_trans (le_of_eq ?_) (mul_le_mul hu hv (by positivity) hu₀)
    rw [mul_pow, sq (exp _), ← exp_add,
      show -((A + B) / 2) / h + -((A + B) / 2) / h = -A / h + -B / h by ring, exp_add]
    ring
  rw [le_inv_mul_iff₀ (by positivity), neg_add, add_div, Real.exp_add]
  apply le_trans _ hs
  have hg := mul_le_mul_of_nonneg_left (rate_gap_absorb hd hh)
    (show 0 ≤ c * exp (-((A + B) / 2) / h) by positivity)
  linarith only [hg]


/-- Full relative estimate for the physical Hermite matrix with the
actual shifted diagonal d_j+exp(-g/h). The intermediate squared radius
V is chosen once inside S²,T². -/
theorem rate_angular_matrix_relative {R S T v σ g : ℝ}
    (hR : 1 ≤ R) (hRS : R < S) (hST : S < T)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ)
    (hg : g < Wigner.Fock.Rate.gamma v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w : ℝ × ℝ → ℂ} {M L : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ L * exp (-σ*|(j:ℝ)|)) →
      ∀ (n m : ℕ) {h : ℝ} (hh : 0 < h), 2*((min n m : ℕ)*h) ≤ S^2 →
      ‖inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n))‖ ≤
        C*L*exp (-(σ-v)) ^ ((n:ℤ)-m).natAbs *
          √(rateTail h g R n * rateTail h g R m) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hS := hR₀.trans_lt hRS
  have hT := hS.trans hST
  obtain ⟨V,hu,hw⟩ := exists_between ((sq_lt_sq₀ hS.le hT.le).mpr hST)
  have hU : 0 < S^2 := by positivity
  have hV : 1 ≤ V := by
    have hS₁ : 1 ≤ S := hR.trans hRS.le
    have hS₂ : 1 ≤ S^2 := one_le_pow₀ hS₁
    exact hS₂.trans hu.le
  have hγ : 0 < Wigner.Fock.Rate.gamma v := (Wigner.Fock.Rate.gamma_bound hv hvc).1
  have hvg : g ≤ V * Wigner.Fock.Rate.gamma v :=
    hg.le.trans (le_mul_of_one_le_left hγ.le hV)
  obtain ⟨C,δ,hC,hδ,H⟩ := rate_angular_matrix_gain hv hvc hσ hU hu hw hvg
  obtain ⟨c,hc,ht⟩ := rate_tail_lower hR₀ hRS g
  refine ⟨C*(c*min δ 1)⁻¹,by positivity,?_⟩
  intro w M L hw hM hz ha n m h hh hcut
  have hz' (z : ℂ) (hz' : ‖z‖^2 < T^2) : ridgeAverage w z = 0 :=
    hz z ((sq_lt_sq₀ (norm_nonneg _) hT.le).mp hz')
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (ha 0 0)
  refine (H hw hM hz' ha n m hh hcut).trans ?_
  have hp := rate_action_absorb hc hh hδ (ht h n hh) (ht h m hh)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ C*L by positivity))
    (show 0 ≤ exp (-(σ-v)) ^ ((n:ℤ)-m).natAbs by positivity)).trans_eq ?_
  ring

#print axioms rateTail_nonneg
#print axioms rate_tail_lower
#print axioms rate_angular_matrix_relative
end Wigner.Strip.Interior
