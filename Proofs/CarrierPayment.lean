module
public import CarrierEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Uniform exponential decay after finite-index correction

Paper I, Lemma 3.4. The threshold for the carrier frequency is chosen
before the test vectors and the negative basis. In particular all of
these vectors may move with the frequency and with the packet center.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Real
open scoped ComplexConjugate Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {k : ℕ}
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ}

/-- Mixed terms of any fixed polynomial order can be absorbed by
reducing the original decay exponent by a factor of four. -/
theorem IndexLE.cross_decay (hk : IndexLE B k) (hB : ∀ u v, B v u = conj (B u v))
    {A D c a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hc : 0 < c) (ha : 0 < a) (d : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ (e : Fin k → E) (u v : E),
      (∀ i j, B (e i) (e j) = if i = j then -1 else 0) →
      (B u u).re ≤ A * exp (-c*a*M) → (B v v).re ≤ A →
      (∀ i, ‖B u (e i)‖ ≤ D * M ^ d * exp (-c*a*M)) →
      (∀ i, ‖B v (e i)‖ ≤ D * M ^ d) →
      ‖B u v‖ ≤ exp (-(c/4)*a*M) := by
  let γ := c / 4 * a
  have hγ : 0 < γ := by unfold γ; positivity
  have hx : Tendsto (fun M : ℝ => exp (-γ*M)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 γ hγ
  have hp := (hx.const_mul A).add
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d+d) γ hγ).const_mul
      (2 * (k:ℝ) * D^2))
  simp only [mul_zero, add_zero] at hp
  filter_upwards [eventually_gt_atTop (0:ℝ), hp.eventually (gt_mem_nhds zero_lt_one)]
    with M hM hpay
  intro e u v he hu hv cu cv
  have hδ : exp (-c*a*M) = exp (-(c/2)*a*M)^2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have hsmall : exp (-c*a*M) ≤ exp (-(c/2)*a*M) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_pos (mul_pos hc ha) hM]
  have hcu (i) : ‖B u (e i)‖ ≤ D * M ^ d * exp (-(c/2)*a*M) :=
    (cu i).trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have heq : exp (-(c/2)*a*M) = exp (-γ*M)*exp (-(c/4)*a*M) := by
    rw [← exp_add]; congr 1; unfold γ; ring
  rw [hδ] at hu
  calc
    _ ≤ (A + 2 * k * (D*M^d)^2) * exp (-(c/2)*a*M) :=
      hk.cross hB he (exp_pos _).le hA hu hv hcu cv
    _ = (A * exp (-γ*M) + (2*(k:ℝ)*D^2) * (M^(d+d) * exp (-γ*M))) *
        exp (-(c/4)*a*M) := by
          rw [heq, Real.rpow_add hM]; ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le (le_of_lt hpay)

#print axioms IndexLE.cross_decay
end Wigner.NegativeCorrection
