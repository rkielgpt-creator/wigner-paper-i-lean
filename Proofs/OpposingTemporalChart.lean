module
public import OpposingTemporalTail

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Join the local saddle estimate to the
large-frequency argument. The local chart hypothesis specifies the
normalized amplitude, Jacobian and dyadic nonstationary pieces. It
does not assume an estimate for the error of the local saddle itself.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingSaddle Flandrin.OpposingByParts
open scoped Interval ComplexConjugate SchwartzMap

def chart (l r M N p L ρ : ℝ) (K J : ℂ) : Prop :=
  ∃ (A : ℝ → 𝓢(ℝ,ℂ)) (e : ℕ → ℂ) (ω : ℂ),
    Continuous (fun v : ℝ × ℝ => A v.1 v.2) ∧
    (∀ x y, y ∉ Icc l r → A x y = 0) ∧
    horizontal A M ∧ horizontal (fun x => third (A x)) M ∧
    (∀ j, ‖e j‖ ≤ N * radius p j ^ 2 * (p / (L * radius p j))^3) ∧
    ‖ω‖ = 1 ∧
    K = (↑(√L*L*ρ):ℂ) * ω * ((↑((p^2)⁻¹):ℂ) * integralXY A (L/p^2) + ∑' j, e j) ∧
    J = (↑(√L*ρ):ℂ) * ω * (↑(2*π):ℂ) * A 0 0

def chartCost (l r M N : ℝ) : ℝ := 2*π*((r-l)*M)*(2*π)^2 + 2*N

variable {l r M N L p ρ a b c d R D C z₀ z₁ : ℝ}

theorem chartCost_nonneg (hl : l ≤ r) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ chartCost l r M N := by
  unfold chartCost
  have h₀ := sub_nonneg.mpr hl
  positivity

theorem chart.bound (hl : l ≤ r) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hp : 0 < p) (hL : p^2 ≤ L) (hρ : 0 ≤ ρ)
    {K J : ℂ} (h : chart l r M N p L ρ K J) :
    ‖K - J‖ ≤ chartCost l r M N * (ρ*p^2/√L) := by
  obtain ⟨A,e,ω,hc,hk,h₁,h₂,he,hω,rfl,rfl⟩ := h
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hv := saddle_and_annuli hc hl hk hM h₁ h₂ hp hL hN he
  have hq : (↑(√L*ρ):ℂ) * ω * (↑(2*π):ℂ) * A 0 0 =
      (↑(√L*L*ρ):ℂ) * ω * ((↑(2*π/L):ℂ) * A 0 0) := by
    have heq : √L*ρ*(2*π) = √L*L*ρ*(2*π/L) := by field_simp
    have h₃ := congrArg Complex.ofReal heq
    rw [Complex.ofReal_mul (√L*ρ),Complex.ofReal_mul (√L*L*ρ)] at h₃
    rw [mul_right_comm _ ω,h₃]
    ring
  rw [hq,← mul_sub,norm_mul,norm_mul,hω,mul_one,Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ √L*L*ρ)).trans ?_
  apply le_of_eq
  change √L*L*ρ * (chartCost l r M N * (p^2/L^2)) = _
  field_simp
  rw [Real.sq_sqrt hL'.le]

variable {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ} {J : ℝ → ℝ → ℂ}

theorem chart_profile (hl : l ≤ r) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C) (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 ≤ ρ)
    (hθ : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R D (Θ z w))
    (hA : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], amplitude c d C p (H z w))
    (hJ : ∀ x, R < |x| → ∀ w ∈ Icc a b, J x w = 0)
    (hI : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b,
      chart l r M N p L ρ (transformed c d z₀ z₁ L ρ Θ H x w) (J x w)) :
    profile a b R ((chartCost l r M N + oscCost c d (1/2) D C * |z₁-z₀|) *
      (ρ*p^2/√L)) (transformed c d z₀ z₁ L ρ Θ H - J) := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h₂ := (show p^2 ≤ p^3 from pow_le_pow_right₀ hp (by decide)).trans hL
  intro x w hw
  simp only [Pi.sub_apply]
  constructor
  · intro hx
    refine ((hI x hx w hw).bound hl hM hN (by positivity) h₂ hρ).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (oscCost_nonneg _ _ _ _ hC) (abs_nonneg _))) (by positivity)
  · intro hx
    rw [hJ x hx w hw,sub_zero]
    exact (tail_bound hR hD hC hp hL' hx hρ (hθ w hw) (hA w hw)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (chartCost_nonneg hl hM hN)) (by positivity)) (sq_nonneg _))

#print axioms chart.bound
#print axioms chart_profile
end Flandrin.OpposingTemporal
