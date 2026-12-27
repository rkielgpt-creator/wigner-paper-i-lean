module
public import OpposingTemporalAcceleration

@[expose] public section

/-!
The uniform derivative hypotheses can be imposed in the original
coordinates, before moving the phase or amplitude. For every spatial
partial of order j ≤ n we use the norm of that partial and of its first
two ordinary Fréchet derivatives, bounded by C p^(j+k), k = 0,1,2.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def Ordinary (S : Set Plane) (p w : ℝ) : ℕ → ℝ → Family → Prop :=
  Nat.rec (motive:=fun _ => ℝ → Family → Prop)
    (fun C F => ∀ z ∈ S, differential_bounds C p F w z)
    (fun _ rec C F => rec C F ∧ ∀ i, rec (C*p) (spatial i F))

variable {S : Set Plane} {C p Y w : ℝ} {n : ℕ} {F : Family} {y : ℝ → Plane}

theorem Ordinary.zero_iff : Ordinary S p w 0 C F ↔
    ∀ z ∈ S, differential_bounds C p F w z := Iff.rfl

theorem Ordinary.succ_iff : Ordinary S p w (n+1) C F ↔
    Ordinary S p w n C F ∧ ∀ i, Ordinary S p w n (C*p) (spatial i F) := Iff.rfl

theorem SmoothFamily.diff (hf : SmoothFamily F) (w : ℝ) : Differentiable ℝ (F w) :=
  ((hf.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp)

theorem travel.spatial_eq (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) (i : Bool) :
    spatial i (travel y F) = travel y (spatial i F) := by
  funext w
  rw [spatial.eq_dir (travel.smooth hf hy),travel.commute hf]

theorem Ordinary.jets (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y)
    (hC : 0 ≤ C) (hp : 1 ≤ p) (hY : 1 ≤ Y) (hv : speed Y y w)
    (h : Ordinary S p w n C F) :
    Jet S p n (2*Y^2*C) (F w) ∧ Jet S p n (2*Y^2*C*p) (travel y F w) ∧
    Jet S p n (2*Y^2*C*p^2) (travel y (travel y F) w) := by
  have hu := travel.smooth hf hy
  have ht := travel.smooth hu hy
  induction n generalizing C F with
  | zero =>
    have hb (z : Plane) (hz : z ∈ S) :=
      travel_estimates hf hy hC hp hY hv ((zero_iff.mp h) z hz)
    exact ⟨Jet.zero_iff.mpr ⟨(hf.diff w).continuous,fun z hz => (hb z hz).1⟩,
      Jet.zero_iff.mpr ⟨(hu.diff w).continuous,fun z hz => (hb z hz).2.1⟩,
      Jet.zero_iff.mpr ⟨(ht.diff w).continuous,fun z hz => (hb z hz).2.2⟩⟩
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih hf hC (succ_iff.mp h).1 hu ht
    have h' (i : Bool) := ih (spatial.smooth hf i) (by positivity) ((succ_iff.mp h).2 i)
      (travel.smooth (spatial.smooth hf i) hy)
      (travel.smooth (travel.smooth (spatial.smooth hf i) hy) hy)
    refine ⟨Jet.succ_iff.mpr ⟨h₀,hf.diff w,fun i => ?_⟩,
      Jet.succ_iff.mpr ⟨h₁,hu.diff w,fun i => ?_⟩,
      Jet.succ_iff.mpr ⟨h₂,ht.diff w,fun i => ?_⟩⟩
    · rw [← spatial.eq_dir hf,mul_assoc (2*Y^2)]
      exact (h' i).1
    · rw [travel.commute hf,mul_assoc (2*Y^2) C p]
      exact (h' i).2.1
    · rw [travel.commute hu,travel.spatial_eq hf hy,
        show 2*Y^2*C*p^2*p = 2*Y^2*(C*p)*p^2 by ring]
      exact (h' i).2.2

end Flandrin.OpposingTemporal.Stationary
