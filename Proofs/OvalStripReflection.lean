module
public import OvalAngularReflection
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Reflection on a strip from a real continuous trace alone.
Horizontal rectangles based on the real line yield Morera's condition
by subtraction, so no derivative limits on the real line are required. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology ComplexConjugate Complex MeasureTheory

variable {b : ℝ} {f : ℂ → ℂ}

private theorem strip_between {x y t : ℝ} (hx : |x| < b) (hy : |y| < b)
    (ht : t ∈ uIcc x y) : |t| < b := by
  rw [abs_lt] at hx hy ⊢
  exact ⟨(lt_min hx.1 hy.1).trans_le ht.1, ht.2.trans_lt (max_lt hx.2 hy.2)⟩

private theorem strip_vertical {s t : ℝ} (hs : |s| < b) (ht : |t| < b)
    (hc : ContinuousOn f {z : ℂ | |z.im| < b}) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume s t := by
  have hv : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
  apply (hc.comp hv.continuousOn _).intervalIntegrable
  intro y hy
  simpa using strip_between hs ht hy

/-- Cauchy-Goursat on either closed half rectangle. -/
private theorem strip_half_rect (hb : 0 < b)
    (hc : ContinuousOn f {z : ℂ | |z.im| < b})
    (hd : ∀ z : ℂ, |z.im| < b → z.im ≠ 0 → DifferentiableAt ℂ f z)
    (x y : ℝ) {s : ℝ} (hs : |s| < b) :
    (∫ u : ℝ in x..y, f (u + ↑(0 : ℝ) * I)) - (∫ u : ℝ in x..y, f (u + s * I)) +
      I • (∫ v : ℝ in (0 : ℝ)..s, f (y + v * I)) -
      I • (∫ v : ℝ in (0 : ℝ)..s, f (x + v * I)) = 0 := by
  have h0 : |(0 : ℝ)| < b := by simpa
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f ⟨x,0⟩ ⟨y,s⟩
    (hc.mono (fun z hz => strip_between h0 hs hz.2)) ?_
  intro z hz
  refine (hd z (strip_between h0 hs (Ioo_subset_Icc_self hz.2)) ?_).differentiableWithinAt
  have h : z.im ∈ Ioo (min 0 s) (max 0 s) := hz.2
  rcases le_total 0 s with pos | neg
  · rw [min_eq_left pos] at h
    exact h.1.ne'
  · rw [max_eq_left neg] at h
    exact h.2.ne

/-- A continuous function on a strip which is holomorphic off its real
diameter is holomorphic throughout. The rectangles can cross that diameter. -/
theorem analytic_strip_of_off_real (hb : 0 < b)
    (hc : ContinuousOn f {z : ℂ | |z.im| < b})
    (hd : ∀ z : ℂ, |z.im| < b → z.im ≠ 0 → DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f {z : ℂ | |z.im| < b} := by
  have ho : IsOpen {z : ℂ | |z.im| < b} := isOpen_lt continuous_im.abs continuous_const
  apply DifferentiableOn.analyticOnNhd _ ho
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp
  refine ⟨?_,hc⟩
  intro z w hzw
  have hz : |z.im| < b := hzw (show z ∈ Rectangle z w from ⟨left_mem_uIcc,left_mem_uIcc⟩)
  have hw : |w.im| < b := hzw (show w ∈ Rectangle z w from ⟨right_mem_uIcc,right_mem_uIcc⟩)
  have h0 : |(0 : ℝ)| < b := by simpa
  have hv (x : ℝ) : (∫ v : ℝ in z.im..w.im, f (x + v * I)) =
      (∫ v : ℝ in (0 : ℝ)..w.im, f (x + v * I)) -
      (∫ v : ℝ in (0 : ℝ)..z.im, f (x + v * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (strip_vertical h0 hz hc x) (strip_vertical hz hw hc x),add_sub_cancel_left]
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq, hv, hv, smul_sub, smul_sub]
  linear_combination strip_half_rect hb hc hd z.re w.re hw - strip_half_rect hb hc hd z.re w.re hz

/-- Continuity on the closed reflected strip, including its real diameter. -/
theorem angularReflection_continuous_strip
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b})
    (hr : ∀ x : ℝ, conj (f x) = f x) :
    ContinuousOn (angularReflection f) {z : ℂ | |z.im| ≤ b} := by
  let U := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b}
  let L := {z : ℂ | -b ≤ z.im ∧ z.im ≤ 0}
  have hu : IsClosed U := (isClosed_le (continuous_const (y := (0 : ℝ))) continuous_im).inter
    (isClosed_le continuous_im (continuous_const (y := b)))
  have hl : IsClosed L := (isClosed_le (continuous_const (y := -b)) continuous_im).inter
    (isClosed_le continuous_im (continuous_const (y := (0 : ℝ))))
  have h1 : ContinuousOn (angularReflection f) U := hc.congr fun _ hz => ite_eq_left hz.1
  have h2 : ContinuousOn (angularReflection f) L := by
    have hm : MapsTo conj L U := by
      intro z hz
      change 0 ≤ (conj z).im ∧ (conj z).im ≤ b
      rw [conj_im]
      exact ⟨neg_nonneg.mpr hz.2,neg_le.mpr hz.1⟩
    apply (hc.comp continuous_conj.continuousOn hm).conj.congr
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · have he : (z.re : ℂ) = z := Complex.ext rfl h.symm
      have hr' := hr z.re
      rw [he] at hr'
      simp [angularReflection,h,conj_eq_iff_im.mpr h,hr']
    · exact ite_eq_right h.not_ge
  apply (h1.union_of_isClosed h2 hu hl).mono
  intro z hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |z.im| ≤ b from hz)
  exact (le_total 0 z.im).imp (fun h => ⟨h,h₂⟩) fun h => ⟨h₁,h⟩

/-- Schwarz reflection on the whole open strip under a continuous real trace. -/
theorem angularReflection_analytic_strip (hb : 0 < b)
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ b})
    (ha : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.im ∧ z.im < b})
    (hr : ∀ x : ℝ, conj (f x) = f x) :
    AnalyticOnNhd ℂ (angularReflection f) {z : ℂ | |z.im| < b} := by
  apply analytic_strip_of_off_real hb ((angularReflection_continuous_strip hc hr).mono
    (fun z hz => (show |z.im| < b from hz).le))
  intro z hz hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  rcases lt_or_gt_of_ne hn with h | h
  · have hc' : DifferentiableAt ℂ f (conj z) :=
      (ha _ (by rw [mem_ofPred_eq,conj_im]; exact ⟨neg_pos.mpr h,neg_lt.mpr h₁⟩)).differentiableAt
    apply (differentiableAt_conj_conj_iff.mpr hc').congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_im (continuous_const (y := (0 : ℝ)))).mem_nhds h]
      with w hw
    exact ite_eq_right (not_le.mpr hw)
  · apply (ha z ⟨h,h₂⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im).mem_nhds h]
      with w hw
    exact ite_eq_left (le_of_lt hw)

theorem angularReflection_periodic {T : ℝ} (hp : Function.Periodic f (T : ℂ)) :
    Function.Periodic (angularReflection f) (T : ℂ) := by
  intro z
  simp [angularReflection,hp z,hp (conj z)]

theorem angularReflection_close {η : ℝ}
    (he : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ b → ‖f z - 1‖ ≤ η)
    {z : ℂ} (hz : |z.im| ≤ b) : ‖angularReflection f z - 1‖ ≤ η := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  unfold angularReflection
  split
  · exact he z (by assumption) h₂
  · rename_i h
    rw [← map_one (conj : ℂ →+* ℂ), ← map_sub, norm_conj]
    exact he (conj z) (by rw [conj_im]; exact neg_nonneg.mpr (le_of_not_ge h))
      (by rw [conj_im]; exact neg_le.mpr h₁)

/-- Cauchy estimates for a smaller strip with a known positive margin. -/
theorem strip_derivatives {δ η : ℝ} (hδ : 0 < δ)
    (ha : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < b + δ})
    (he : ∀ z : ℂ, |z.im| < b + δ → ‖f z - 1‖ ≤ η)
    (n : ℕ) {z : ℂ} (hz : |z.im| < b) :
    ‖iteratedDeriv n (fun w => f w - 1) z‖ ≤ n.factorial * η / δ ^ n := by
  have hsub : Metric.closedBall z δ ⊆ {w : ℂ | |w.im| < b + δ} := by
    intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    have hs := (abs_im_le_norm (w - z)).trans hw
    rw [sub_im] at hs
    exact show |w.im| < b + δ by linarith [abs_sub_abs_le_abs_sub w.im z.im]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hδ
    ((ha.differentiableOn.mono
      (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl.sub_const 1)
    (fun w hw => he w (hsub (Metric.sphere_subset_closedBall hw)))

#print axioms analytic_strip_of_off_real
#print axioms angularReflection_continuous_strip
#print axioms angularReflection_analytic_strip
#print axioms angularReflection_periodic
#print axioms angularReflection_close
#print axioms strip_derivatives

end Wigner.Oval
