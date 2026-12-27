module
public import OpposingTemporalLocalCut

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f : ι → E → ℝ}

theorem Control.smooth_all (h : Control univ f) (i : ι) : ContDiff ℝ ∞ (f i) :=
  contDiff_iff_contDiffAt.mpr fun x => h.smooth i x (mem_univ x)

theorem Control.subset (h : Control univ f) (S : Set E) : Control S f :=
  h.mono (subset_univ S)

theorem jet_two_hess {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

theorem JetTwo.envelope {u : Plane → ℝ} {ε : ℝ} {x : Plane}
    (h : JetTwo {x} u ε) (hs : ContDiff ℝ ∞ u) : Envelope ε x u := by
  refine ⟨hs,?_,fun v => ?_,fun v z => ?_⟩
  · simpa [norm_iteratedFDeriv_zero] using h 0 (by decide) x rfl
  · have h₁ := h 1 (by decide) x rfl
    rw [norm_iteratedFDeriv_one] at h₁
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_of_opNorm_le _ h₁ _
  · have h₂ := h 2 (by decide) x rfl
    rw [jet_two_hess] at h₂
    rw [directional.second hs,← Real.norm_eq_abs,mul_right_comm]
    exact ContinuousLinearMap.le_of_opNorm_le _
      (ContinuousLinearMap.le_of_opNorm_le _ h₂ _) _

theorem Control.envelope {S : Set Plane} {f : ι → Plane → ℝ}
    (h : Control S f) (hs : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∀ x ∈ S, Envelope C x (f i) := by
  obtain ⟨C,hC,hc⟩ := h.up 2
  refine ⟨C,hC,fun i x hx => JetTwo.envelope ?_ (hs i)⟩
  intro n hn y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact hc n hn i x hx

theorem Plane_at {u : ℝ → ℝ → ℝ} {ε t w : ℝ} (hs : smooth u)
    (h : JetTwo {(t,w)} (Function.uncurry u) ε) :
    |du u t w| ≤ ε ∧ |du (du u) t w| ≤ ε ∧ |du (dw u) t w| ≤ ε := by
  have he := h.envelope hs
  have hd : ∀ i, ‖axis i‖ = 1 := by intro i; cases i <;> simp [axis,Prod.norm_def]
  change |Function.uncurry (du u) (t,w)| ≤ ε ∧
    |Function.uncurry (du (du u)) (t,w)| ≤ ε ∧ |Function.uncurry (du (dw u)) (t,w)| ≤ ε
  rw [hs.left.du_eq,hs.right.du_eq,hs.du_eq,hs.dw_eq]
  change |directional (Function.uncurry u) (axis true) (t,w)| ≤ ε ∧
    |directional (directional (Function.uncurry u) (axis true)) (axis true) (t,w)| ≤ ε ∧
    |directional (directional (Function.uncurry u) (axis false)) (axis true) (t,w)| ≤ ε
  exact ⟨by simpa only [hd,mul_one,directional,grad] using he.grad (axis true),
    by simpa only [hd,mul_one,directional,grad] using he.hess (axis true) (axis true),
    by simpa only [hd,mul_one,directional,grad] using he.hess (axis false) (axis true)⟩

theorem JetTwo.point {u : Plane → ℝ} {ε : ℝ} (h : JetTwo univ u ε) (x : Plane) :
    JetTwo {x} u ε :=
  fun n hn y _ => h n hn y (mem_univ _)

theorem Control.du {u : ι → ℝ → ℝ → ℝ}
    (h : Control univ (fun i => Function.uncurry (u i))) :
    Control univ (fun i => Function.uncurry (Stationary.du (u i))) := by
  have he : ∀ i, Stationary.smooth (u i) := h.smooth_all
  simp_rw [fun i => (he i).du_eq]
  exact h.dir (axis true)

theorem Control.dw {u : ι → ℝ → ℝ → ℝ}
    (h : Control univ (fun i => Function.uncurry (u i))) :
    Control univ (fun i => Function.uncurry (Stationary.dw (u i))) := by
  have he : ∀ i, Stationary.smooth (u i) := h.smooth_all
  simp_rw [fun i => (he i).dw_eq]
  exact h.dir (axis false)

theorem duw_div (u : ℝ → ℝ → ℝ) (R t w : ℝ) :
    du (dw (fun x y => u x y / R)) t w = du (dw u) t w / R := by
  simp only [du,dw,deriv_div_const]

end Flandrin.OpposingTemporal.Stationary.Local
