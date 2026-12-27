module
public import OpposingTemporalDirect

@[expose] public section

/-!
The physical gradient separation follows from the two pure and two mixed
second partial derivatives. This treats the structural temporal phase and
small arbitrary perturbations of z(1-t/4) by the very same estimate.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

def Hessian (c d z₀ z₁ m M ε : ℝ) (P : Plane → ℝ) :=
  ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d,
    DifferentiableAt ℝ (fun u => grad P true (u,t)) z ∧
    DifferentiableAt ℝ (fun u => grad P false (u,t)) z ∧
    DifferentiableAt ℝ (fun u => grad P true (z,u)) t ∧
    DifferentiableAt ℝ (fun u => grad P false (z,u)) t ∧
    |deriv (fun u => grad P true (u,t)) z| ≤ M ∧
    m ≤ |deriv (fun u => grad P false (u,t)) z| ∧
    m ≤ |deriv (fun u => grad P true (z,u)) t| ∧
    |deriv (fun u => grad P false (z,u)) t| ≤ ε

def inverseCost (m M ε : ℝ) := (m+M+ε)/(m^2-M*ε)

variable {a b c d z₀ z₁ R D C L p ρ K B m M ε : ℝ} {P : Plane → ℝ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem inverseCost.nonneg (hm : 0 < m) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : M*ε < m^2) :
    0 ≤ inverseCost m M ε :=
  div_nonneg (by positivity) (sub_nonneg.mpr hsmall.le)

theorem interval_slope {f : ℝ → ℝ} {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hd : ∀ u ∈ Icc a b, DifferentiableAt ℝ f u) :
    ∃ u ∈ Icc a b, |f x - f y| = |deriv f u| * |x-y| := by
  by_cases he : x = y
  · exact ⟨x,hx,by simp [he]⟩
  have hs : [[x,y]] ⊆ Icc a b := by
    intro u hu
    exact ⟨(le_min hx.1 hy.1).trans hu.1,hu.2.trans (max_le hx.2 hy.2)⟩
  obtain ⟨u,hu,he'⟩ := slope_point he (fun u h => hd u (hs h))
  refine ⟨u,hs hu,?_⟩
  rw [he',abs_div,div_mul_cancel₀ _ (abs_pos.mpr (sub_ne_zero.mpr he)).ne']

theorem Hessian.separates (h : Hessian c d z₀ z₁ m M ε P)
    (hm : 0 < m) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : M*ε < m^2) :
    separation (box c d z₀ z₁) (inverseCost m M ε) P := by
  rintro ⟨z,t⟩ ⟨hz,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩
  obtain ⟨i,hi,ei⟩ := interval_slope (f:=fun u => grad P true (u,t)) hz hy
    (fun u hu => (h u hu t ht).1)
  obtain ⟨j,hj,ej⟩ := interval_slope (f:=fun u => grad P false (u,t)) hz hy
    (fun u hu => (h u hu t ht).2.1)
  obtain ⟨k,hk,ek⟩ := interval_slope (f:=fun u => grad P true (y,u)) ht hs
    (fun u hu => (h y hy u hu).2.2.1)
  obtain ⟨l,hl,el⟩ := interval_slope (f:=fun u => grad P false (y,u)) ht hs
    (fun u hu => (h y hy u hu).2.2.2.1)
  have hi' := mul_le_mul_of_nonneg_right (h i hi t ht).2.2.2.2.1 (abs_nonneg (z-y))
  have hj' := mul_le_mul_of_nonneg_right (h j hj t ht).2.2.2.2.2.1 (abs_nonneg (z-y))
  have hk' := mul_le_mul_of_nonneg_right (h y hy k hk).2.2.2.2.2.2.1 (abs_nonneg (t-s))
  have hl' := mul_le_mul_of_nonneg_right (h y hy l hl).2.2.2.2.2.2.2 (abs_nonneg (t-s))
  rw [← ei] at hi'
  rw [← ej] at hj'
  rw [← ek] at hk'
  rw [← el] at hl'
  let T := |grad P true (z,t) - grad P true (y,s)|
  let U := |grad P false (z,t) - grad P false (y,s)|
  have ht' : m * |t-s| ≤ M*|z-y| + T := by
    refine hk'.trans ?_
    rw [abs_sub_comm] at hi'
    exact (abs_sub_le _ (grad P true (z,t)) _).trans (add_le_add hi' le_rfl)
  have hz' : m * |z-y| ≤ U + ε*|t-s| := by
    refine hj'.trans ?_
    rw [abs_sub_comm] at hl'
    exact (abs_sub_le _ (grad P false (y,s)) _).trans (add_le_add le_rfl hl')
  have hT : 0 ≤ T := abs_nonneg _
  have hU : 0 ≤ U := abs_nonneg _
  change ‖((z,t) : Plane)-(y,s)‖ ≤ inverseCost m M ε * (T+U)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
    inverseCost,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hsmall)]
  have hden := sub_pos.mpr hsmall
  rw [max_mul_of_nonneg _ _ hden.le]
  apply max_le
  · nlinarith only [mul_le_mul_of_nonneg_left ht' hε,mul_le_mul_of_nonneg_left hz' hm.le,
      mul_nonneg hm.le hT,mul_nonneg hM hT,mul_nonneg hM hU,mul_nonneg hε hU]
  · nlinarith only [mul_le_mul_of_nonneg_left ht' hm.le,mul_le_mul_of_nonneg_left hz' hM,
      mul_nonneg hm.le hU,mul_nonneg hM hT,mul_nonneg hε hT,mul_nonneg hε hU]

theorem temporal_crude (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (hm : 0 < m) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : M*ε < m^2) (hB : 1 ≤ B)
    (hP : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b, regular (box c d z₀ z₁) B 4 (phi Θ x w))
    (hh : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b, Hessian c d z₀ z₁ m M ε (phi Θ x w))
    (hA : ∀ w ∈ Icc a b, Jet (box c d z₀ z₁) p 4 C (entry H w))
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      (profileCost a b R * (tailCost c d z₀ z₁ D C +
        stationaryCost (1+2*inverseCost m M ε) B 4*C) / √(2*π)) * (√L*ρ) * ‖f‖ :=
  direct_crude h (inverseCost.nonneg hm hM hε hsmall) hB hP
    (fun x hx w hw => (hh x hx w hw).separates hm hM hε hsmall) hA f

#print axioms temporal_crude
end Flandrin.OpposingTemporal.Stationary
