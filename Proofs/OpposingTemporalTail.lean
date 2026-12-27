module
public import OpposingTemporalExpansion

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. The large-output-frequency estimate
with N = 2. The frequency x is outside |x| ≤ R. The normalized phase
derivative (∂ᵁθ - x)/x has modulus at least one half, uniformly in x.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingByParts Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate

def tailPhase (c d R D : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∃ q u v : ℝ → ℝ, phaseJet c d θ q u v ∧
    ∀ w ∈ [[c,d]], |q w| ≤ R/2 ∧ |u w| ≤ D ∧ |v w| ≤ D

variable {c d R D C L x p ρ : ℝ} {θ : ℝ → ℝ} {A : ℝ → ℂ}

theorem tail_slice (hR : 1 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hL : 0 < L) (hx : R < |x|) (hθ : tailPhase c d R D θ) (hA : amplitude c d C p A) :
    ‖∫ w in c..d, A w * wave (L * (θ w - x*w))‖ ≤
      oscCost c d (1/2) D C * p^2 / (L^2 * |x|^2) := by
  have hx₁ : 1 ≤ |x| := hR.trans hx.le
  have hx₀ : 0 < |x| := lt_of_lt_of_le zero_lt_one hx₁
  have hx' : x ≠ 0 := abs_pos.mp hx₀
  obtain ⟨q,u,v,⟨hq,hu,hv,hc⟩,hb⟩ := hθ
  obtain ⟨U,V,hU,hV,hc',h₀,h₁,h₂,h₃,hb'⟩ := hA
  let f (w : ℝ) := (q w - x) / x
  have hf (w : ℝ) (hw : w ∈ [[c,d]]) :
      HasDerivAt (fun t => L * (θ t - x*t)) (L*x*f w) w := by
    rw [show L*x*f w = L*(q w - x*1) by unfold f; field_simp]
    exact ((hq w hw).sub ((hasDerivAt_id' w).const_mul x)).const_mul L
  have hg (w : ℝ) (hw : w ∈ [[c,d]]) : HasDerivAt f (u w / x) w :=
    ((hu w hw).sub_const x).div_const x
  have hk (w : ℝ) (hw : w ∈ [[c,d]]) :
      (1/2:ℝ) ≤ |f w| ∧ |u w / x| ≤ D ∧ |v w / x| ≤ D := by
    obtain ⟨hi,hj,hl⟩ := hb w hw
    unfold f
    rw [abs_div,abs_div,abs_div,le_div_iff₀ hx₀,div_le_iff₀ hx₀,div_le_iff₀ hx₀]
    refine ⟨?_,hj.trans (le_mul_of_one_le_right hD hx₁),hl.trans (le_mul_of_one_le_right hD hx₁)⟩
    have hs := abs_sub_abs_le_abs_sub x (q w)
    rw [abs_sub_comm x] at hs
    linarith only [hs,hi,hx]
  have hh := nonstationary (by norm_num : (0:ℝ)<1/2) hD hC hp hf hg
    (v:=fun w => v w / x) (fun w hw => (hv w hw).div_const x) (hc.div_const x)
    hk hU hV hc' h₀ h₁ h₂ h₃ hb'
  rw [abs_mul,abs_of_pos hL] at hh
  refine hh.trans ?_
  have he : oscCost c d (1/2) D C * p^2 / (L^2 * |x|^2) =
      oscCost c d (1/2) D C / (L*|x| / p)^2 := by
    rw [div_pow,mul_pow,div_div_eq_mul_div]
  rw [he]
  exact div_le_div_of_nonneg_left (oscCost_nonneg _ _ _ _ hC) (by positivity)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2)

def transformed (c d z₀ z₁ L ρ : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ → ℂ) (x w : ℝ) : ℂ :=
  (↑(√L * L * ρ):ℂ) *
    ∫ z in z₀..z₁, ∫ t in c..d, H z w t * wave (L * (Θ z w t - x*t))

variable {z₀ z₁ : ℝ} {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem tail_bound (hR : 1 ≤ R) (hD : 0 ≤ D) (hC : 0 ≤ C) (hp : 1 ≤ p)
    (hL : 0 < L) (hx : R < |x|) (hρ : 0 ≤ ρ) {w : ℝ}
    (hθ : ∀ z ∈ [[z₀,z₁]], tailPhase c d R D (Θ z w))
    (hA : ∀ z ∈ [[z₀,z₁]], amplitude c d C p (H z w)) :
    ‖transformed c d z₀ z₁ L ρ Θ H x w‖ ≤
      (oscCost c d (1/2) D C * |z₁-z₀|) * (ρ*p^2/√L) / |x|^2 := by
  rw [transformed,norm_mul,Complex.norm_of_nonneg (by positivity)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=z₀) (b:=z₁)
    (fun z hz => tail_slice hR hD hC hp hL hx
      (hθ z (Ioc_subset_Icc_self hz)) (hA z (Ioc_subset_Icc_self hz)))
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ √L * L * ρ)).trans ?_
  apply le_of_eq
  have hx₀ : 0 < |x| := lt_trans (by positivity) hx
  field_simp
  rw [Real.sq_sqrt hL.le]

#print axioms tail_slice
#print axioms tail_bound
end Flandrin.OpposingTemporal
