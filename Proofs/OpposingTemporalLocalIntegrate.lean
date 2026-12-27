module
public import OpposingTemporalLocalWindow

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι : Type} {a b r : ℝ} (q : Retraction a b r)
  {f : ι → ℝ → ℝ}

def extend (q : Retraction a b r) (f : ℝ → ℝ) (x : ℝ) :=
  f a + ∫ s in a..x, deriv f (q.map s)

theorem Control.composed (h : Control (collar a b r) f) (i : ι) :
    ContDiff ℝ ∞ (fun x => deriv (f i) (q.map x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h.der.smooth i _ (q.image x)).comp x q.smooth.contDiffAt

theorem Control.integrated (h : Control (collar a b r) f) (i : ι) (x : ℝ) :
    HasDerivAt (extend q (f i)) (deriv (f i) (q.map x)) x := by
  have hc := (h.composed q i).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem Control.der_ext (h : Control (collar a b r) f) (i : ι) :
    deriv (extend q (f i)) = fun x => deriv (f i) (q.map x) :=
  funext fun x => (h.integrated q i x).deriv

theorem Control.der_ext_twice (h : Control (collar a b r) f) (i : ι) (x : ℝ) :
    deriv (deriv (extend q (f i))) x = deriv (deriv (f i)) (q.map x) * deriv q.map x := by
  rw [h.der_ext q i]
  exact (((h.der.smooth i _ (q.image x)).differentiableAt (by simp)).hasDerivAt.comp x
    (q.smooth.differentiable (by simp) x).hasDerivAt).deriv

theorem Control.ext_smooth (h : Control (collar a b r) f) (i : ι) :
    ContDiff ℝ ∞ (extend q (f i)) :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (h.integrated q i x).differentiableAt,
    by rw [h.der_ext q i]; exact h.composed q i⟩

theorem Control.ext_eq (h : Control (collar a b r) f) (i : ι) {x : ℝ} (hx : x ∈ Icc a b) :
    extend q (f i) x = f i x := by
  have he : ∀ y ∈ [[a,x]], HasDerivAt (f i) (deriv (f i) (q.map y)) y := by
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    have hy' : y ∈ Icc a b := ⟨hy.1,hy.2.trans hx.2⟩
    have hs := h.smooth i _ (q.image y)
    rw [q.fixed y hy'] at hs ⊢
    exact (hs.differentiableAt (by simp)).hasDerivAt
  unfold extend
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he
    ((h.composed q i).continuous.intervalIntegrable _ _)]
  ring

theorem Control.ext_compact (h : Control (collar a b r) f)
    (hab : a ≤ b) {S : Set ℝ} (hS : IsCompact S) :
    Control S (fun i => extend q (f i)) := by
  refine ⟨fun i _ _ => (h.ext_smooth q i).contDiffAt, ?_⟩
  rintro (_|n)
  · obtain ⟨A,hA,ha⟩ := h.value
    obtain ⟨B,hB,hb⟩ := h.der.value
    obtain ⟨D,hd⟩ := hS.exists_bound_of_continuousOn
      ((continuous_id.sub (continuous_const (y:=a))).continuousOn)
    refine ⟨A+B*|D|,by positivity, fun i x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have h₀ := q.image a
    rw [q.fixed a ⟨le_rfl,hab⟩] at h₀
    have h₁ : |x-a| ≤ |D| := (hd x hx).trans (le_abs_self _)
    refine (norm_add_le _ _).trans (add_le_add (ha i a h₀) ?_)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ => hb i _ (q.image y))).trans (mul_le_mul_of_nonneg_left h₁ hB)
  · obtain ⟨A,hA,ha⟩ := (h.der.pull hS q.smooth (fun x _ => q.image x)).bounds n
    refine ⟨A,hA,fun i x hx => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',h.der_ext q i,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ha i x hx

end Flandrin.OpposingTemporal.Stationary.Local
