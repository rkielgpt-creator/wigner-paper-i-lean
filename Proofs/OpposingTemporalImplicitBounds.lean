module
public import OpposingTemporalAlong

@[expose] public section

/-!
Control both derivatives of a scalar implicit root from a lower bound
on the derivative in the scalar variable and bounds on the first two
Fréchet derivatives of the defining function.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def graphCost (δ D : ℝ) := (1+D/δ) + D*(1+D/δ)^2/δ

theorem graphCost.one_le {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) :
    1 ≤ graphCost δ D :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ D/δ)).trans
    (le_add_of_nonneg_right (by positivity))

variable {D δ w : ℝ} {f : ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem implicit_bounds (hf : smooth f) (hz : ContDiff ℝ ∞ z)
    (hD : 0 ≤ D) (hδ : 0 < δ)
    (hd : du f (z w) w ≤ -δ)
    (hb : bounded₂ D f (z w) w)
    {x : ℝ} (hs : ∀ t, f (z t) t = x) :
    ‖tangent z w‖ ≤ graphCost δ D ∧ ‖bending z w‖ ≤ graphCost δ D := by
  let F := fderiv ℝ (Function.uncurry f) (graph z w)
  let H := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (graph z w)
  have h₁ : (0:ℝ) = F (tangent z w) := by
    have h := graph_chain hf hz w
    rw [show composeGraph f z = fun _ => x from funext hs] at h
    simpa only [deriv_const] using h
  have h₂ : (0:ℝ) = H (tangent z w) (tangent z w) + F (bending z w) := by
    have h := graph_second hf hz w
    rw [show composeGraph f z = fun _ => x from funext hs] at h
    simpa only [deriv_const,deriv_const'] using h
  have ha : du f (z w) w = F (axis true) := congrFun hf.du_eq (z w,w)
  have hneg : δ ≤ |F (axis true)| := by
    rw [← ha]
    linarith only [hd,neg_le_abs (du f (z w) w)]
  have aux (u C : ℝ) (hh : |u*F (axis true)| ≤ C) : |u| ≤ C/δ := by
    rw [le_div_iff₀ hδ]
    rw [abs_mul] at hh
    exact (mul_le_mul_of_nonneg_left hneg (abs_nonneg _)).trans hh
  have ht : ‖tangent z w‖ ≤ 1+D/δ := by
    have hs' : tangent z w = deriv z w • axis true + axis false := by
      ext <;> simp [tangent,axis]
    rw [hs',map_add,map_smul,smul_eq_mul] at h₁
    have ht' := F.le_of_opNorm_le hb.2.1 (axis false)
    rw [show ‖axis false‖ = 1 by simp [axis,Prod.norm_def],mul_one,Real.norm_eq_abs] at ht'
    have hr : |deriv z w| ≤ D/δ := aux _ _ (by
      rw [eq_neg_of_add_eq_zero_left h₁.symm,abs_neg]
      exact ht')
    rw [tangent,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_one]
    exact max_le (hr.trans (le_add_of_nonneg_left zero_le_one)) (le_add_of_nonneg_right (by positivity))
  have h₃ := (H.le_of_opNorm_le hb.2.2 _).trans (mul_le_mul_of_nonneg_left ht hD)
  have h₄ := ((H _).le_of_opNorm_le h₃ _).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have ha' : |deriv (deriv z) w| ≤ D*(1+D/δ)^2/δ := by
    have he : bending z w = deriv (deriv z) w • axis true := by ext <;> simp [bending,axis]
    rw [he,map_smul,smul_eq_mul] at h₂
    apply aux
    rw [eq_neg_of_add_eq_zero_right h₂.symm,abs_neg,← Real.norm_eq_abs]
    exact h₄.trans (le_of_eq (by ring))
  refine ⟨ht.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [bending,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_eq_left (abs_nonneg _)]
  exact ha'.trans (le_add_of_nonneg_left (by positivity))

end Flandrin.OpposingTemporal.Stationary
