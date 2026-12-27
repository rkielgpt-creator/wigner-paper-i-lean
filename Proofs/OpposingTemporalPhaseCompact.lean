module
public import OpposingTemporalFamilies

@[expose] public section

/-!
The ordinary phase and gradient derivative bounds on the retained frequency
band follow automatically by compactness at fixed phase.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem Ordinary.jet {S : Set Plane} {p w C : ℝ} {F : Family} {n : ℕ}
    (hf : SmoothFamily F) (h : Ordinary S p w n C F) :
    Jet S p n C (F w) := by
  induction n generalizing C F with
  | zero => exact Jet.zero_iff.mpr ⟨(hf.diff w).continuous,fun z hz => (zero_iff.mp h z hz).1⟩
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := succ_iff.mp h
    refine Jet.succ_iff.mpr ⟨ih hf h₀,hf.diff w,fun i => ?_⟩
    rw [← spatial.eq_dir hf]
    exact ih (spatial.smooth hf i) (h₁ i)

theorem Parametric.fixed {F : ℝ → Family} (hf : Parametric F) (x : ℝ) : SmoothFamily (F x) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

namespace Model

theorem raw_parametric (h : Model μ ρ α γ φ) : Parametric (rawPhase α γ φ ρ) := by
  have he : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane =>
      physical α γ φ ρ 0 q.2.1 q.2.2 - q.1*q.2.2.2) :=
    ((h.physical_smooth 0).comp contDiff_snd).sub
      (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have he' : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => physical α γ φ ρ q.1 q.2.1 q.2.2) := by
    simpa only [physical,phi,zero_mul,sub_zero] using he
  exact (Complex.ofRealCLM.contDiff.comp he').mul contDiff_const

def gradFamily (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ : ℝ) (i : Bool) (x : ℝ) : Family :=
  fun w => component (grad (physical α γ φ ρ x w) i)

theorem grad_parametric (h : Model μ ρ α γ φ) (i : Bool) :
    Parametric (gradFamily α γ φ ρ i) := by
  have hw : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => q.2.1) := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => q.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => q.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have he : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane =>
      grad (physical α γ φ ρ q.1 q.2.1) i (q.2.2.1,q.2.2.2)) := by
    cases i
    · simp only [h.second_grad]
      exact ((h.smoothA.comp hz).neg.add (h.smoothF.left.comp (ht.prodMk hw))).sub contDiff_fst
    · simp only [h.first_grad]
      exact (contDiff_const.sub (((smooth_deriv h.smoothA).comp hz).mul ht)).sub
        ((((smooth_deriv h.smoothC).comp hz).mul contDiff_const).mul hw)
  exact Complex.ofRealCLM.contDiff.comp he

theorem regular_exists (h : Model μ ρ α γ φ) {S : Set Plane} (hs : IsCompact S)
    (R a b : ℝ) (n : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular S B n (physical α γ φ ρ x w) := by
  obtain ⟨U,hu,hU⟩ := (h.grad_parametric true).ordinary R a b hs n
  obtain ⟨V,_,hV⟩ := (h.grad_parametric false).ordinary R a b hs n
  refine ⟨max U V,hu.trans (le_max_left _ _),fun x hx w hw => ⟨h.slice_diff x w,?_⟩⟩
  rintro (_|_)
  · exact ((hV x hx w hw).increase (le_max_right _ _)).jet ((h.grad_parametric false).fixed x)
  · exact ((hU x hx w hw).increase (le_max_left _ _)).jet ((h.grad_parametric true).fixed x)

end Model
end Flandrin.OpposingTemporal.Stationary
