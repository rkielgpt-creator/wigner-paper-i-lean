module
public import CarrierLocalError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Absorb the moment and position errors into one numerical exponent.
The choice of exponent precedes the dilation parameter. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Set Filter Topology

theorem height_decay_absorb {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ L : ℝ in atTop, ∀ M : ℝ, 0 < M → M ≤ L →
      √2 * (4*M*exp (-L/32)+(M/2)*exp (-(L/2))) + 2*M*exp (-c*L) ≤
        exp (-d*L) := by
  let d := min (1/32) c / 2
  have hd : 0 < d := by unfold d; positivity
  have hlim : Tendsto (fun L : ℝ => 12 * L * exp (-d*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).const_mul 12
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds zero_lt_one)]
    with L hL he
  intro M hM hML
  let E := exp (-(2*d)*L)
  have ha : 2*d ≤ 1/32 := by unfold d; linarith [min_le_left (1/32:ℝ) c]
  have hb : 2*d ≤ c := by unfold d; linarith [min_le_right (1/32:ℝ) c]
  have h₁ : exp (-L/32) ≤ E := exp_le_exp.mpr (by nlinarith)
  have h₂ : exp (-(L/2)) ≤ E := exp_le_exp.mpr (by nlinarith)
  have h₃ : exp (-c*L) ≤ E := exp_le_exp.mpr (by nlinarith)
  have hs : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
  have hE : 0 < E := exp_pos _
  calc
    _ ≤ 2 * (4*M*E+(M/2)*E) + 2*M*E :=
      add_le_add (mul_le_mul hs (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ ≤ 12 * L * E := by nlinarith [mul_le_mul_of_nonneg_right hML hE.le]
    _ = 12 * L * exp (-d*L) * exp (-d*L) := by
      rw [mul_assoc (12*L), ← exp_add, show -d*L + -d*L = -(2*d)*L by ring]
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le he.le

#print axioms height_decay_absorb
end Wigner.NegativeCorrection
