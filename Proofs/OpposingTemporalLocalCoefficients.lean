module
public import OpposingTemporalLocalGeometry

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

theorem Control.eventual {S : Set Plane} {f : ι → Plane → ℝ}
    (h : Control S f) (hs : ∀ i, ContDiff ℝ ∞ (f i)) :
    ∀ᶠ D in atTop, ∀ i, ∀ x ∈ S, Envelope D x (f i) := by
  obtain ⟨C,_,hc⟩ := h.envelope hs
  filter_upwards [eventually_ge_atTop C] with D hd
  exact fun i x hx => (hc i x hx).increase hd

theorem Control.lift {s : Set ℝ} {f : ι → ℝ → ℝ}
    (h : Control s f) (hs : ∀ i, ContDiff ℝ ∞ (f i)) (hk : IsCompact s) (a b : ℝ) :
    ∀ᶠ D in atTop, ∀ i, ∀ x ∈ s ×ˢ [[a,b]], Envelope D x (fun p => f i p.1) :=
  (h.pull (hk.prod (isCompact_uIcc (a:=a) (b:=b))) contDiff_fst (fun _ hp => hp.1)).eventual
    (fun i => (hs i).comp contDiff_fst)

theorem Scaled.ext (g : Scaled q ρ φ η T) :
    Control univ (fun i => Function.uncurry (fun t w => q.fieldExt (φ i) t w / ρ i^2)) := by
  have he (i : ι) : Function.uncurry (fun t w => q.fieldExt (φ i) t w / ρ i^2) =
      truncate q.planeMap (fun x => φ i x.1 x.2 / ρ i^2) := by
    funext x
    change q.planeMap.cut x * φ i x.1 x.2 / ρ i^2 = q.planeMap.cut x * (φ i x.1 x.2 / ρ i^2)
    exact mul_div_assoc _ _ _
  simp_rw [he]
  exact g.normalized.trunc q.planeMap

theorem Scaled.duw (g : Scaled q ρ φ η T) :
    Control univ (fun i (p : Plane) => du (dw (q.fieldExt (φ i))) p.1 p.2 / ρ i^2) := by
  have he (i : ι) : (fun p : Plane => du (dw (q.fieldExt (φ i))) p.1 p.2 / ρ i^2) =
      Function.uncurry (du (dw (fun t w => q.fieldExt (φ i) t w / ρ i^2))) :=
    funext fun p => (duw_div _ _ _ _).symm
  rw [funext he]
  exact g.ext.dw.du

theorem Data.scalar (h : Data q ρ α γ φ ε η) (g : Scaled q ρ φ η T) (l k : ℝ) :
    ∃ D, 1 ≤ D ∧ ∀ i, ∀ z ∈ Icc l k, ∀ t w, w ∈ [[a,b]] →
      Coefficients (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) (ρ i) D z t w := by
  have ha : Control (Icc l k) (fun i => q.timeExt (α i)) :=
    h.alpha.ext_compact q.timeMap q.time isCompact_Icc
  have hc : Control (Icc l k) (fun i => q.timeExt (γ i)) :=
    h.gamma.ext_compact q.timeMap q.time isCompact_Icc
  have sa := fun i => (h.model i).smoothA
  have sc := fun i => (h.model i).smoothC
  apply Filter.Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop q.width,
    ha.lift sa isCompact_Icc a b,ha.der.lift (fun i => smooth_deriv (sa i)) isCompact_Icc a b,
    hc.der.lift (fun i => smooth_deriv (sc i)) isCompact_Icc a b,
    ha.der.der.lift (fun i => smooth_deriv (smooth_deriv (sa i))) isCompact_Icc a b,
    hc.der.der.lift (fun i => smooth_deriv (smooth_deriv (sc i))) isCompact_Icc a b,
    h.global_field.du.eventual h.global_field.du.smooth_all,
    h.global_field.du.du.eventual h.global_field.du.du.smooth_all,
    g.duw.eventual g.duw.smooth_all] with D hd hu h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨hd,fun i z hz t w hw =>
    ⟨(q.input_abs hw).trans hu,h₀ i (z,w) ⟨hz,hw⟩,h₁ i (z,w) ⟨hz,hw⟩,
      h₂ i (z,w) ⟨hz,hw⟩,h₃ i (z,w) ⟨hz,hw⟩,h₄ i (z,w) ⟨hz,hw⟩,
      h₅ i (t,w) (mem_univ _),h₆ i (t,w) (mem_univ _),h₇ i (t,w) (mem_univ _)⟩⟩

end Flandrin.OpposingTemporal.Stationary.Local
