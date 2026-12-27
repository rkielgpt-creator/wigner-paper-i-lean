module
public import OpposingTemporalKernel
public import OpposingTemporalAmplitude

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. The leading stationary-phase operator,
including its √L ρ prefactor. The phase hypothesis records the bounds
for differences of critical values used after differentiating in W.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingByParts Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate

def separated (a b m D ρ : ℝ) (Ψ : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  ∃ d u v : ℝ → ℝ, (∀ w ∈ [[a,b]],
    HasDerivAt (fun t => Ψ x t - Ψ y t) (ρ^2*(x-y)*d w) w) ∧
    (∀ w ∈ [[a,b]], HasDerivAt d (u w) w) ∧
    (∀ w ∈ [[a,b]], HasDerivAt u (v w) w) ∧ ContinuousOn v [[a,b]] ∧
    ∀ w ∈ [[a,b]], m ≤ |d w| ∧ |u w| ≤ D ∧ |v w| ≤ D

def leading (L ρ : ℝ) (Ψ : ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℂ) (x w : ℝ) : ℂ :=
  (↑(√L * ρ) : ℂ) * H x w * wave (L * Ψ x w)

variable {a b m D ρ C p L : ℝ} {Ψ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℂ}

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg,wave_add]
  simp only [wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem leading_prod (hL : 0 ≤ L) (x y w : ℝ) :
    leading L ρ Ψ H x w * conj (leading L ρ Ψ H y w) =
      (↑(L*ρ^2) : ℂ) * ((H x w * conj (H y w)) * wave (L * (Ψ x w - Ψ y w))) := by
  rw [show L * ρ^2 = (√L * ρ)^2 by rw [mul_pow,Real.sq_sqrt hL] ]
  simp only [mul_sub,wave_sub,leading,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem leading_gram (hm : 0 < m) (hD : 0 ≤ D) (hp : 1 ≤ p) (hL : 0 < L) (hρ : 0 < ρ)
    {x y : ℝ} (hΨ : separated a b m D ρ Ψ x y)
    (hx : amplitude a b C p (H x)) (hy : amplitude a b C p (H y)) :
    ‖∫ w in a..b, leading L ρ Ψ H x w * conj (leading L ρ Ψ H y w)‖ ≤
      oscCost a b m D (4*C^2) * L * ρ^2 / (1 + L * ρ^2 * |x-y| / p)^2 := by
  obtain ⟨d,u,v,hθ,hd,hu,hv,hdb⟩ := hΨ
  obtain ⟨U,V,hU,hV,hc,h₀,h₁,h₂,h₃,hb⟩ := hx.mul (by positivity) hy.conjugate
  have he (w : ℝ) (hw : w ∈ [[a,b]]) :
      HasDerivAt (fun t => L * (Ψ x t - Ψ y t)) (L*ρ^2*(x-y)*d w) w := by
    rw [show L*ρ^2*(x-y)*d w = L*(ρ^2*(x-y)*d w) by ring]
    exact (hθ w hw).const_mul L
  have h := nonstationary hm hD (by positivity : 0 ≤ 4*C^2) hp he hd hu hv hdb
    hU hV hc h₀ h₁ h₂ h₃ hb
  rw [abs_mul,abs_of_pos (by positivity : 0 < L * ρ^2)] at h
  simp only [leading_prod hL.le, intervalIntegral.integral_const_mul, norm_mul,
    Complex.norm_of_nonneg (by positivity : 0 ≤ L*ρ^2)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L*ρ^2)).trans ?_
  exact le_of_eq (by ring)

theorem leading_bound (hab : a ≤ b) (hm : 0 < m) (hD : 0 ≤ D)
    (hp : 1 ≤ p) (hL : 0 < L) (hρ : 0 < ρ)
    {S : Set ℝ} (hs : IsCompact S) (hk : ∀ x ∉ S, ∀ w ∈ Icc a b, H x w = 0)
    (hc : Continuous (Function.uncurry (leading L ρ Ψ H)))
    (hΨ : ∀ x ∈ S, ∀ y ∈ S, separated a b m D ρ Ψ x y)
    (hH : ∀ x ∈ S, amplitude a b C p (H x)) (u : energy a b) :
    MemLp (applyKernel (leading L ρ Ψ H) u) 2 ∧
    ltwo (applyKernel (leading L ρ Ψ H) u) ≤ √(oscCost a b m D (4*C^2)*π*p) * ‖u‖ := by
  have h₀ (x : ℝ) (hx : x ∉ S) (w : ℝ) (hw : w ∈ Icc a b) : leading L ρ Ψ H x w = 0 := by
    rw [leading,hk x hx w hw,mul_zero,zero_mul]
  have hC := oscCost_nonneg a b m D (by positivity : 0 ≤ 4*C^2)
  refine temporal_kernel hab hc hs h₀ hC hL hρ (by positivity) ?_ u
  intro x y
  by_cases hxy : x ∈ S ∧ y ∈ S
  · exact leading_gram hm hD hp hL hρ (hΨ x hxy.1 y hxy.2) (hH x hxy.1) (hH y hxy.2)
  have hz : EqOn (fun w => leading L ρ Ψ H x w * conj (leading L ρ Ψ H y w))
      (fun _ => (0:ℂ)) [[a,b]] := by
    intro w hw
    rw [uIcc_of_le hab] at hw
    by_cases hx : x ∈ S
    · simp only [h₀ y (fun hy => hxy ⟨hx,hy⟩) w hw,map_zero,mul_zero]
    · simp only [h₀ x hx w hw,zero_mul]
  rw [intervalIntegral.integral_congr hz]
  simp only [intervalIntegral.integral_zero,norm_zero]
  positivity

#print axioms leading_gram
#print axioms leading_bound
end Flandrin.OpposingTemporal
