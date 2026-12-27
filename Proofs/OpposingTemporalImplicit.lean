module
public import OpposingTemporalSchwarz
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
A scalar equation depending on two parameters, with its scalar derivative
bounded above by a negative constant, has a unique global root. The local
implicit function theorem and uniqueness show that this root is smooth.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

theorem invert_line (f : ℝ →L[ℝ] ℝ) (h : f 1 ≠ 0) : f.IsInvertible := by
  have hv (x : ℝ) : f x = x*f 1 := by
    simpa only [smul_eq_mul,mul_one] using f.map_smul x 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := f
      invFun := fun x => x/f 1
      map_add' := map_add f
      map_smul' := f.map_smul
      left_inv := fun x => by dsimp only; rw [hv x,mul_div_cancel_right₀ _ h]
      right_inv := fun x => by rw [hv (x/f 1),div_mul_cancel₀ _ h]
      continuous_toFun := f.continuous
      continuous_invFun := continuous_id.div_const _ }
  exact ⟨e,rfl⟩

theorem negative_root {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : Differentiable ℝ f) (hd : ∀ x, deriv f x ≤ -m) : ∃! x, f x = 0 := by
  let r := |f 0|/m + 1
  have hr : 0 < r := by unfold r; positivity
  have hb : |f 0| ≤ m*r := by
    unfold r
    rw [mul_add,mul_div_cancel₀ _ hm.ne']
    linarith only [hm]
  have hs (x y : ℝ) (hx : x < y) : f y-f x ≤ -m*(y-x) := by
    obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope f hx hf.continuous.continuousOn hf.differentiableOn
    exact (div_le_iff₀ (sub_pos.mpr hx)).mp (hz.symm.trans_le (hd z))
  have hl : 0 ≤ f (-r) := by
    linarith only [hs (-r) 0 (neg_neg_of_pos hr), (abs_le.mp hb).1]
  have hu : f r ≤ 0 := by linarith only [hs 0 r hr,(abs_le.mp hb).2]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' (neg_le_self hr.le)
    hf.continuous.continuousOn (show (0:ℝ) ∈ Icc (f r) (f (-r)) from ⟨hu,hl⟩)
  exact ⟨x,hx,fun y hy => (strictAnti_of_deriv_neg
    (fun x => (hd x).trans_lt (neg_neg_of_pos hm))).injective (hy.trans hx.symm)⟩

theorem implicit_root {F : Plane × ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : ContDiff ℝ ∞ F) (hd : ∀ p z, deriv (fun t => F (p,t)) z ≤ -m) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ p, F (p,g p) = 0 ∧ ∀ t, F (p,t) = 0 → t = g p := by
  have hj (p : Plane) (z : ℝ) := ((hf.differentiable (by simp)) (p,z)).hasFDerivAt.comp_hasDerivAt z
    (HasDerivAt.prodMk (hasDerivAt_const z p) (hasDerivAt_id' z))
  have he (p : Plane) : ∃! z, F (p,z) = 0 :=
    negative_root hm (fun z => (hj p z).differentiableAt) (hd p)
  choose g hg huniq using (show ∀ p, ∃ z, F (p,z) = 0 ∧ ∀ t, F (p,t)=0 → t=z from he)
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,fun p => ⟨hg p,huniq p⟩⟩
  intro p
  have h₀ := (hf.contDiffAt : ContDiffAt ℝ ∞ F (p,g p))
  have hI : ((fderiv ℝ F (p,g p)).comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible := by
    apply invert_line
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,← (hj p (g p)).deriv]
    exact ((hd p (g p)).trans_lt (neg_neg_of_pos hm)).ne
  have h₁ := h₀.contDiffAt_implicitFunction (by simp) hI
  apply h₁.congr_of_eventuallyEq
  filter_upwards [h₀.eventually_apply_implicitFunction (by simp) hI] with q hq
  exact (huniq q _ (hq.trans (hg p))).symm

end Flandrin.OpposingTemporal.Stationary
