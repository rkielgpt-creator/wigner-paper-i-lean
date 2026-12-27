module
public import OpposingTemporalError
public import OpposingSaddleAnnuli

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Pass from a bounded-frequency expansion
and an order-two tail to operator estimates. The leading term need
only have a compact frequency support. The stronger estimate also
uses the mixed-derivative hypotheses of leading_of_mixed.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingSaddle Flandrin.OpposingByParts
open scoped Interval ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace

variable {a b B C R L p ρ m D : ℝ} {K J : ℝ → ℝ → ℂ}

/-- Bounds in the bounded frequency chart and outside it. -/
def profile (a b R B : ℝ) (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ x, ∀ w ∈ Icc a b, (|x| ≤ R → ‖K x w‖ ≤ B) ∧
    (R < |x| → ‖K x w‖ ≤ B / |x|^2)

theorem profile.estimate (hR : 1 ≤ R) (hB : 0 ≤ B) (h : profile a b R B K)
    (x : ℝ) (w : ℝ) (hw : w ∈ Icc a b) :
    ‖K x w‖^2 ≤ (B*(1+R^2))^2 * (1+x^2)⁻¹ := by
  have he : ‖K x w‖ ≤ B*(1+R^2)/(1+x^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rcases le_or_gt |x| R with hx | hx
    · have h₁ : x^2 ≤ R^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      exact mul_le_mul ((h x w hw).1 hx) (add_le_add le_rfl h₁) (by positivity) hB
    · have h₂ : 1 ≤ x^2 := by
        rw [← sq_abs]
        exact one_le_pow₀ (hR.trans hx.le)
      have h₃ := (h x w hw).2 hx
      rw [sq_abs, le_div_iff₀ (by linarith only [h₂])] at h₃
      have h₄ : ‖K x w‖ ≤ B := (le_mul_of_one_le_right (norm_nonneg _) h₂).trans h₃
      rw [mul_add,mul_one,mul_add,mul_one]
      exact add_le_add h₄ (h₃.trans (le_mul_of_one_le_right hB (one_le_pow₀ hR)))
  rw [← div_eq_mul_inv]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (le_self_pow₀ (by simpa using sq_nonneg x : 1 ≤ 1+x^2) (by decide))

def profileCost (a b R : ℝ) : ℝ := (1+R^2)*√(π*(b-a))

theorem profileCost_nonneg (a b R : ℝ) : 0 ≤ profileCost a b R := by
  unfold profileCost
  positivity

theorem profile.bound (hab : a ≤ b) (hR : 1 ≤ R) (hB : 0 ≤ B) (h : profile a b R B K)
    (hc : Continuous (Function.uncurry K)) (u : energy a b) :
    MemLp (applyKernel K u) 2 ∧
      ltwo (applyKernel K u) ≤ profileCost a b R * B * ‖u‖ := by
  obtain ⟨hi,hb⟩ := kernel_error hab (by positivity : 0 ≤ B*(1+R^2)) hc (h.estimate hR hB) u
  exact ⟨hi,hb.trans (le_of_eq (by unfold profileCost; ring))⟩

theorem profile.scaled (hab : a ≤ b) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (h : profile a b R (B*(ρ*p^2/√L)) K)
    (hc : Continuous (Function.uncurry K)) (u : energy a b) :
    MemLp (applyKernel K u) 2 ∧
    ltwo (applyKernel K u) ≤ profileCost a b R * B * √p * ‖u‖ ∧
    ltwo (applyKernel K u) ≤ profileCost a b R * B * (√L * ρ) * ‖u‖ := by
  obtain ⟨hi,hk⟩ := h.bound hab hR (by positivity) hc u
  rw [← mul_assoc (profileCost a b R) B] at hk
  obtain ⟨h₁,h₂⟩ := expansion_error hp hL hρ.le hρ₁
  have h₀ := mul_nonneg (profileCost_nonneg a b R) hB
  exact ⟨hi,hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h₀)
    (norm_nonneg _)),hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ h₀)
    (norm_nonneg _))⟩

theorem expansion_crude (hab : a ≤ b) (hR : 1 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hK : Continuous (Function.uncurry K)) (hJ : Continuous (Function.uncurry J))
    (h₁ : profile a b R (C * (√L*ρ)) J)
    (h₂ : profile a b R (B * (ρ*p^2/√L)) (K-J)) (u : energy a b) :
    MemLp (applyKernel K u) 2 ∧
    ltwo (applyKernel K u) ≤ profileCost a b R * (B+C) * (√L*ρ) * ‖u‖ := by
  obtain ⟨hi,hj⟩ := h₁.bound hab hR (by positivity) hJ u
  obtain ⟨hm,_,hk⟩ := h₂.scaled hab hR hB hp hL hρ hρ₁ (hK.sub hJ) u
  have he : applyKernel K u = applyKernel (K-J) u + applyKernel J u := by
    rw [← kernel_add (K:=K-J) (hK.sub hJ) hJ u,sub_add_cancel]
  rw [he]
  exact ⟨hm.add hi, (ltwo_add hm hi).trans ((add_le_add hk hj).trans (le_of_eq (by ring)))⟩

theorem expansion_refined (hab : a ≤ b) (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hm : 0 < m) (hD : 0 ≤ D)
    {Ψ d u v : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℂ} {S : Set ℝ}
    (hs : IsCompact S) (hz : ∀ x ∉ S, ∀ w ∈ Icc a b, H x w = 0)
    (hK : Continuous (Function.uncurry K)) (hJ : Continuous (Function.uncurry (leading L ρ Ψ H)))
    (hj : ∀ x ∈ S, phaseJet a b (Ψ x) (d x) (u x) (v x))
    (h : ∀ x ∈ S, ∀ y ∈ S, mixed a b m D ρ x y d u v)
    (hH : ∀ x ∈ S, amplitude a b C p (H x))
    (h₂ : profile a b R (B * (ρ*p^2/√L)) (K-leading L ρ Ψ H)) (f : energy a b) :
    MemLp (applyKernel K f) 2 ∧
    ltwo (applyKernel K f) ≤ (profileCost a b R * B + √(oscCost a b m D (4*C^2)*π)) *
      √p * ‖f‖ := by
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨hi,hj'⟩ := leading_of_mixed hab hm hD hp hL' hρ hs hz hJ hj h hH f
  obtain ⟨hn,hk,_⟩ := h₂.scaled hab hR hB hp hL hρ hρ₁ (hK.sub hJ) f
  have he : applyKernel K f =
      applyKernel (K-leading L ρ Ψ H) f + applyKernel (leading L ρ Ψ H) f := by
    rw [← kernel_add (K:=K-leading L ρ Ψ H) (hK.sub hJ) hJ f,sub_add_cancel]
  rw [he]
  rw [Real.sqrt_mul (mul_nonneg (oscCost_nonneg _ _ _ _ (by positivity)) pi_pos.le)] at hj'
  exact ⟨hn.add hi, (ltwo_add hn hi).trans ((add_le_add hk hj').trans (le_of_eq (by ring)))⟩

#print axioms expansion_crude
#print axioms expansion_refined
end Flandrin.OpposingTemporal
