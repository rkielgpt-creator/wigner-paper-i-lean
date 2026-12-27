module
public import OvalNearDiskInversion

@[expose] public section

/-! The explicit perturbation size conditions for near-disk inversion. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology

variable {r : ℂ → ℝ} {b L δ α A : ℝ} {J : ℂ → ℂ}

/-- The explicit logarithmic hypothesis implies the smallness budget with
the exact power of the perturbation parameter. -/
theorem power_budget (hδ : 0 < δ) (hα : 0 < α) (hA : 0 < A)
    (hL : L = Real.log (1/δ)) (hL' : 1 ≤ L)
    (hsize : 2/α * Real.log (64*A/(Real.exp (-b)*α)) ≤ L) :
    L * (A * δ ^ α) ≤ Real.exp (-b) / 32 := by
  let d := Real.exp (-b)
  let x := α * L / 2
  have hd : 0 < d := Real.exp_pos _
  have hlog : Real.log (64*A/(d*α)) ≤ x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hα] at hsize
    unfold d x
    linarith
  have he := (div_le_iff₀ (mul_pos hd hα)).mp
    ((Real.log_le_iff_le_exp (by positivity)).mp hlog)
  have hδ' : δ ^ α = (Real.exp x * Real.exp x)⁻¹ := by
    rw [Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_neg]
    unfold x
    rw [hL,one_div,Real.log_inv]
    ring_nf
  have hx' : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [hδ',← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hpos : 0 < L := by linarith
  calc
    L * A ≤ L * (Real.exp x * (d * α) / 64) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = d / 32 * (Real.exp x * x) := by unfold x; ring
    _ ≤ d / 32 * (Real.exp x * Real.exp x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx' (Real.exp_pos _).le)
        (by positivity)

/-- Inversion with the sufficient logarithmic size conditions from the
near-disk estimate. The inner-circle estimate retains exponent α. -/
theorem near_disk_power_strip (hb : 0 < b) (hδ : 0 < δ)
    (hα : 0 < α) (hα' : α ≤ 1) (hA : 3 ≤ A)
    (hL : L = Real.log (1/δ)) (hL' : 1 ≤ L)
    (hsep : Real.log (6/(1-Real.exp (-b))) ≤ L)
    (hsize : 2/α * Real.log (64*A/(Real.exp (-b)*α)) ≤ L)
    (hc : ContinuousOn r {u | ‖u‖ = 1})
    (hr : ∀ u, ‖u‖ = 1 → r u ∈ Icc 1 (1+δ))
    (hJ : DiffContOnCl ℂ J (shell (momentRadius r) (Real.exp (-b - 1/L))))
    (ht : ∀ u, ‖u‖ = 1 → J (momentRadius r u • u) = (r u : ℂ)^2 - 1)
    (hi : ∀ w : ℂ, ‖w‖ = Real.exp (-b - 1/L) → ‖J w‖ ≤ A * δ ^ α) :
    StripEstimate r b L (A * δ ^ α) := by
  have hA' : 0 < A := by linarith
  have hd := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have h1 : 0 < 1 - Real.exp (-b) := sub_pos.mpr hd
  have h := (Real.log_le_iff_le_exp (by positivity)).mp hsep
  rw [hL,Real.exp_log (by positivity),div_le_div_iff₀ h1 hδ] at h
  have hδ' : δ ≤ 1 := by linarith [Real.exp_pos (-b)]
  have hpow : δ ≤ δ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ' hα'
  have hη : 3 * δ ≤ A * δ ^ α := mul_le_mul hA hpow hδ.le hA'.le
  refine near_disk_inversion hb hL' (by positivity) (power_budget hδ hα hA' hL hL' hsize)
    hc ?_ hJ ht hi
  intro u hu
  obtain ⟨hlo,hhi⟩ := hr u hu
  have hs : r u ^ 2 - 1 ≤ 3 * δ := by nlinarith
  exact ⟨hlo, hs.trans hη, by linarith⟩

#print axioms power_budget
#print axioms near_disk_power_strip

end Wigner.Oval.BoundaryQuotient
