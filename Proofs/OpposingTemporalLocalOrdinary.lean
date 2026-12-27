module
public import OpposingTemporalLocalPlane

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι : Type} {S : Set Plane} {W : Set ℝ}

theorem Control.ordinary {F : ι → Family}
    (h : Control (W ×ˢ S) (fun i => Function.uncurry (F i))) (n : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ i, ∀ w ∈ W, Ordinary S 1 w n C (F i) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.up 2
    refine ⟨C,hC,fun i w hw => Ordinary.zero_iff.mpr fun z hz => ?_⟩
    have d := fun k hk => hb k hk i (w,z) ⟨hw,hz⟩
    have h₀ := d 0 (by decide)
    have h₁ := d 1 (by decide)
    have h₂ := d 2 (by decide)
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₁
    rw [jet_two_hess] at h₂
    simp only [differential_bounds,mul_one,one_pow]
    exact ⟨h₀,h₁,h₂⟩
  | succ n ih =>
    obtain ⟨A,hA,h₀⟩ := ih h
    obtain ⟨B,_,h₁⟩ := ih (F:=fun i => spatial true (F i)) (h.dir (0,axis true))
    obtain ⟨C,_,h₂⟩ := ih (F:=fun i => spatial false (F i)) (h.dir (0,axis false))
    let M := max A (max B C)
    have ha : A ≤ M := le_max_left _ _
    have hb : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hc : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨M,hA.trans ha,fun i w hw =>
      Ordinary.succ_iff.mpr ⟨(h₀ i w hw).increase ha,?_⟩⟩
    rw [mul_one]
    rintro (_|_)
    · exact (h₂ i w hw).increase hc
    · exact (h₁ i w hw).increase hb

theorem grad_slice {F : RealFamily} (h : ContDiff ℝ ∞ (Function.uncurry F))
    (j : Bool) (w : ℝ) (z : Plane) :
    grad (F w) j z = fderiv ℝ (Function.uncurry F) (w,z) (0,axis j) := by
  have hg : HasFDerivAt (fun z : Plane => (w,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) z :=
    (hasFDerivAt_const (𝕜:=ℝ) w z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  have hd := (h.differentiable (by simp) (w,z)).hasFDerivAt.comp z hg
  have he : fderiv ℝ (F w) z = _ := hd.fderiv
  rw [grad,he]
  rfl

variable {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ} {ρ x : ι → ℝ} {μ : ℝ}

theorem Control.gradient
    (h : Control (W ×ˢ S) (fun i => Function.uncurry (physical (α i) (γ i) (φ i) (ρ i) (x i))))
    (hs : ∀ i, Model μ (ρ i) (α i) (γ i) (φ i)) (j : Bool) :
    Control (W ×ˢ S) (fun i => Function.uncurry
      (Model.gradFamily (α i) (γ i) (φ i) (ρ i) j (x i))) := by
  have he (i : ι) : Function.uncurry (Model.gradFamily (α i) (γ i) (φ i) (ρ i) j (x i)) =
      fun p => Complex.ofRealCLM (fderiv ℝ
        (Function.uncurry (physical (α i) (γ i) (φ i) (ρ i) (x i))) p (0,axis j)) := by
    funext p
    change (grad (physical (α i) (γ i) (φ i) (ρ i) (x i) p.1) j p.2 : ℂ) = _
    rw [grad_slice ((hs i).physical_smooth (x i))]
    rfl
  simp_rw [he]
  exact (h.dir (0,axis j)).linear Complex.ofRealCLM

theorem Control.regular
    (h : Control (W ×ˢ S) (fun i => Function.uncurry (physical (α i) (γ i) (φ i) (ρ i) (x i))))
    (hs : ∀ i, Model μ (ρ i) (α i) (γ i) (φ i)) (n : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ i, ∀ w ∈ W, Stationary.regular S B n
      (physical (α i) (γ i) (φ i) (ρ i) (x i) w) := by
  obtain ⟨U,hu,hU⟩ := (h.gradient hs true).ordinary n
  obtain ⟨V,_,hV⟩ := (h.gradient hs false).ordinary n
  refine ⟨max U V,hu.trans (le_max_left _ _),fun i w hw => ⟨(hs i).slice_diff _ _,?_⟩⟩
  rintro (_|_)
  · exact ((hV i w hw).increase (le_max_right _ _)).jet (((hs i).grad_parametric false).fixed _)
  · exact ((hU i w hw).increase (le_max_left _ _)).jet (((hs i).grad_parametric true).fixed _)

theorem Control.raw
    (h : Control (W ×ˢ S) (fun i => Function.uncurry (physical (α i) (γ i) (φ i) (ρ i) (x i)))) :
    Control (W ×ˢ S) (fun i => Function.uncurry (rawPhase (α i) (γ i) (φ i) (ρ i) (x i))) := by
  exact h.linear ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)

end Flandrin.OpposingTemporal.Stationary.Local
