module
public import OpposingTemporalCanonical

@[expose] public section

/-!
Ordinary differentiation along a translating center. Transport preserves
support. The spatial derivatives commute with transport because the
translation velocity is independent of the spatial variable.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

abbrev SmoothFamily (F : Family) := ContDiff ℝ ∞ (Function.uncurry F)

def travel (y : ℝ → Plane) (F : Family) : Family :=
  fun w z => fderiv ℝ (Function.uncurry F) (w,z) (1,_root_.deriv y w)

def spatial (i : Bool) (F : Family) : Family :=
  fun w z => fderiv ℝ (Function.uncurry F) (w,z) (0,axis i)

variable {F : Family} {y : ℝ → Plane}

theorem travel.smooth (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) :
    SmoothFamily (travel y F) := by
  have hd : ContDiff ℝ ∞ (deriv y) :=
    (hy.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const.prodMk (hd.comp contDiff_fst))

theorem travel.support (y : ℝ → Plane) (F : Family) :
    tsupport (Function.uncurry (travel y F)) ⊆ tsupport (Function.uncurry F) := by
  refine (closure_minimal ?_ (isClosed_tsupport (fderiv ℝ (Function.uncurry F)))).trans
    (tsupport_fderiv_subset ℝ)
  rintro ⟨w,z⟩ h
  apply subset_tsupport
  intro hn
  apply h
  change fderiv ℝ (Function.uncurry F) (w,z) = 0 at hn
  simp [Function.uncurry,travel,hn]

theorem travel.deriv (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) :
    frameDeriv y F (travel y F) := by
  intro w z
  have h := ((hy.differentiable (by simp)) w).hasDerivAt.add_const z
  exact (hf.differentiable (by simp) (w,y w+z)).hasFDerivAt.comp_hasDerivAt
    (f:=fun t => (t,y t+z)) w (HasDerivAt.prodMk (hasDerivAt_id' w) h)

theorem spatial.smooth (hf : SmoothFamily F) (i : Bool) : SmoothFamily (spatial i F) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem spatial.eq_dir (hf : SmoothFamily F) (i : Bool) (w : ℝ) :
    spatial i F w = dir i (F w) := by
  funext z
  have hg : HasFDerivAt (fun z : Plane => (w,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) z :=
    (hasFDerivAt_const (𝕜:=ℝ) w z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  have h := (hf.differentiable (by simp) (w,z)).hasFDerivAt.comp z hg
  have he : fderiv ℝ (F w) z = _ := h.fderiv
  rw [dir,he]
  rfl

theorem travel.commute (hf : SmoothFamily F) (y : ℝ → Plane) (i : Bool) (w : ℝ) :
    dir i (travel y F w) = travel y (spatial i F) w := by
  funext z
  have hd := (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp)) (w,z)).hasFDerivAt
  have hg : HasFDerivAt (fun z : Plane => (w,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) z :=
    (hasFDerivAt_const (𝕜:=ℝ) w z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  have h₁ := (hd.comp z hg).clm_apply (hasFDerivAt_const ((1,_root_.deriv y w):ℝ × Plane) z)
  have h₂ := hd.clm_apply (hasFDerivAt_const ((0,axis i):ℝ × Plane) (w,z))
  have he : fderiv ℝ (travel y F w) z = _ := h₁.fderiv
  have he' : fderiv ℝ (Function.uncurry (spatial i F)) (w,z) = _ := h₂.fderiv
  change fderiv ℝ (travel y F w) z (axis i) =
    fderiv ℝ (Function.uncurry (spatial i F)) (w,z) (1,_root_.deriv y w)
  rw [he,he']
  simp
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

def vanishes (y : ℝ → Plane) (F : Family) :=
  (∀ w, F w (y w) = 0) ∧ ∀ i w, dir i (F w) (y w) = 0

theorem travel.zero (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y)
    (h : ∀ w, F w (y w) = 0) (w : ℝ) : travel y F w (y w) = 0 := by
  have h' := travel.deriv hf hy w 0
  simp only [add_zero,h] at h'
  exact h'.unique (hasDerivAt_const w 0)

theorem vanishes.travel (hf : SmoothFamily F) (hy : ContDiff ℝ ∞ y) (h : vanishes y F) :
    vanishes y (Stationary.travel y F) := by
  refine ⟨travel.zero hf hy h.1,fun i w => ?_⟩
  rw [travel.commute hf]
  exact travel.zero (spatial.smooth hf i) hy
    (fun s => by rw [spatial.eq_dir hf]; exact h.2 i s) w

end Flandrin.OpposingTemporal.Stationary
