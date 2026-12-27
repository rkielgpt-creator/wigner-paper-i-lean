module
public import OpposingTemporalPhysicalJets

@[expose] public section

/-!
Uniform two-jet estimates for the reciprocal longitudinal slope. These
only require a slope lower bound and two derivative bounds at the point.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

variable {f : RealMap} {A B μ : ℝ} {p : Plane}

theorem directional.const (a : ℝ) (v : Plane) :
    directional (fun _ => a) v = fun _ => 0 := by
  funext q
  simp [directional]

theorem Envelope.const (p : Plane) {a : ℝ} (ha : |a| ≤ A) :
    Envelope A p (fun _ => a) := by
  have h := (abs_nonneg _).trans ha
  refine ⟨contDiff_const,ha,fun v => ?_,fun v u => ?_⟩
  · rw [directional.const,abs_zero]
    positivity
  · rw [directional.const,directional.const,abs_zero]
    positivity

theorem directional.snd (v : Plane) : directional Prod.snd v = fun _ => v.2 := by
  funext q
  have hs : fderiv ℝ Prod.snd q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [directional,hs]
  rfl

theorem Envelope.snd (hA : 1 ≤ A) (hp : |p.2| ≤ A) :
    Envelope A p Prod.snd := by
  refine ⟨contDiff_snd,hp,fun v => ?_,fun v u => ?_⟩
  · rw [directional.snd,← Real.norm_eq_abs]
    exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg _) hA)
  · rw [directional.snd,directional.const,abs_zero]
    positivity

def reciprocalCost (μ A : ℝ) :=
  μ⁻¹ + A/μ^2 + (A*μ⁻¹+2*(A*(A/μ^2)))/μ

theorem Envelope.inv (h : Envelope A p f) (hμ : 0 < μ) (hs : μ ≤ f p) (hn : ∀ q, f q ≠ 0) :
    Envelope (reciprocalCost μ A) p f⁻¹ := by
  have ha := h.nonneg
  have hi : ContDiff ℝ ∞ f⁻¹ := h.smooth.inv hn
  have h₀ : |f⁻¹ p| ≤ μ⁻¹ := by
    rw [Pi.inv_apply,abs_inv,abs_of_pos (hμ.trans_le hs)]
    exact inv_anti₀ hμ hs
  have he (v : Plane) : directional f v*f⁻¹ + f*directional f⁻¹ v = fun _ => 0 := by
    rw [← directional.mul h.smooth hi,
      show f*f⁻¹ = fun _ => 1 by funext q; exact mul_inv_cancel₀ (hn q),directional.const]
  have prod {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have divide {x C : ℝ} (hx : |f p*x| ≤ C) : |x| ≤ C/μ := by
    rw [le_div_iff₀ hμ,mul_comm]
    rw [abs_mul] at hx
    exact (mul_le_mul_of_nonneg_right (hs.trans (le_abs_self _)) (abs_nonneg _)).trans hx
  have h₁ (v : Plane) : |directional f⁻¹ v p| ≤ A/μ^2*‖v‖ := by
    have hv := congrFun (he v) p
    simp only [Pi.mul_apply,Pi.add_apply] at hv
    have hh : |f p*directional f⁻¹ v p| ≤ A*‖v‖*μ⁻¹ := by
      rw [eq_neg_of_add_eq_zero_right hv,abs_neg]
      exact prod (h.grad v) h₀
    exact (divide hh).trans (le_of_eq (by field_simp))
  refine ⟨hi,h₀.trans ?_,fun v => (h₁ v).trans ?_,fun v u => ?_⟩
  · unfold reciprocalCost
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · unfold reciprocalCost
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
  · have hv := directional.smooth h.smooth v
    have hv' := directional.smooth hi v
    have hd := congrArg (fun g => directional g u p) (he v)
    rw [directional.const,directional.add (f:=directional f v*f⁻¹) (g:=f*directional f⁻¹ v)
      (hv.mul hi) (h.smooth.mul hv'),directional.mul hv hi,directional.mul h.smooth hv'] at hd
    simp only [Pi.mul_apply,Pi.add_apply] at hd
    have eq : f p*directional (directional f⁻¹ v) u p =
        -(directional (directional f v) u p*f⁻¹ p + directional f v p*directional f⁻¹ u p +
          directional f u p*directional f⁻¹ v p) := by linarith only [hd]
    have hd' := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (prod (h.hess v u) h₀) (prod (h.grad v) (h₁ u))))
      (prod (h.grad u) (h₁ v)))
    have hm : |f p*directional (directional f⁻¹ v) u p| ≤
        (A*μ⁻¹+2*(A*(A/μ^2)))*‖v‖*‖u‖ := by
      rw [eq,abs_neg]
      exact hd'.trans (le_of_eq (by ring))
    refine (divide hm).trans ?_
    rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)) (norm_nonneg _)

end Flandrin.OpposingTemporal.Stationary
