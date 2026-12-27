module
public import OpposingTemporalLocalOrdinary

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

/-- A smooth map into a given open enlargement, equal to the identity
on a neighborhood of the original interval. -/
structure Guard (a b r : ℝ) where
  map : ℝ → ℝ
  smooth : ContDiff ℝ ∞ map
  image : ∀ x, map x ∈ collar a b r
  fixed : ∀ x ∈ collar a b (r/2), map x = x

variable {a b c d z₀ z₁ r : ℝ} {ι : Type}

def guardInterval (hab : a ≤ b) (hr : 0 < r) : Guard a b r := by
  let q := retraction (a:=a-r/2) (b:=b+r/2) (by linarith) (half_pos hr)
  refine ⟨q.map,q.smooth,?_,fun x hx => q.fixed x (Ioo_subset_Icc_self hx)⟩
  intro x
  have hx := q.image x
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def region (a b c d z₀ z₁ r : ℝ) :=
  collar a b r ×ˢ (collar z₀ z₁ r ×ˢ collar c d r)

def regionBox (a b c d z₀ z₁ : ℝ) := Icc a b ×ˢ box c d z₀ z₁

structure BoxGuard (a b c d z₀ z₁ r : ℝ) where
  map : ℝ × Plane → ℝ × Plane
  smooth : ContDiff ℝ ∞ map
  image : ∀ p, map p ∈ region a b c d z₀ z₁ r
  fixed : ∀ p ∈ regionBox a b c d z₀ z₁, map =ᶠ[𝓝 p] id

def guardBox (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁) (hr : 0 < r) :
    BoxGuard a b c d z₀ z₁ r := by
  let u := guardInterval hab hr
  let v := guardInterval hz hr
  let t := guardInterval hcd hr
  refine ⟨fun p => (u.map p.1,v.map p.2.1,t.map p.2.2),
    (u.smooth.comp contDiff_fst).prodMk
      ((v.smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk
       (t.smooth.comp (contDiff_snd.comp contDiff_snd))),
    fun _ => ⟨u.image _,v.image _,t.image _⟩,?_⟩
  intro p hp
  have ho : IsOpen (region a b c d z₀ z₁ (r/2)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hm : p ∈ region a b c d z₀ z₁ (r/2) :=
    ⟨collar.inside (half_pos hr) hp.1,collar.inside (half_pos hr) hp.2.1,
      collar.inside (half_pos hr) hp.2.2⟩
  filter_upwards [ho.eventually_mem hm] with p hp
  simp only [u.fixed _ hp.1,v.fixed _ hp.2.1,t.fixed _ hp.2.2,id]

abbrev Phase := ℝ → ℝ → ℝ → ℝ
def phaseFunction (Θ : Phase) := Function.uncurry (view Θ)

namespace BoxGuard

variable (g : BoxGuard a b c d z₀ z₁ r) {Θ : ι → Phase}

def extend (F : Phase) (z w t : ℝ) := phaseFunction F (g.map (w,z,t))

theorem smooth_ext (h : Control (region a b c d z₀ z₁ r) (fun i => phaseFunction (Θ i))) (i : ι) :
    RegularFamily (view (g.extend (Θ i))) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (h.smooth i _ (g.image p)).comp p g.smooth.contDiffAt

theorem control (h : Control (region a b c d z₀ z₁ r) (fun i => phaseFunction (Θ i))) :
    Control (regionBox a b c d z₀ z₁) (fun i => phaseFunction (g.extend (Θ i))) :=
  h.pull (isCompact_Icc.prod (box.compact _ _ _ _)) g.smooth (fun p _ => g.image p)

theorem coord_eq {P Q : RealFamily} {p : ℝ × Plane}
    (h : Function.uncurry P =ᶠ[𝓝 p] Function.uncurry Q) (i : Bool) :
    Function.uncurry (coord i P) =ᶠ[𝓝 p] Function.uncurry (coord i Q) :=
  h.fderiv.fun_comp (fun L : (ℝ × Plane) →L[ℝ] ℝ => L (0,axis i))

theorem near {F : Phase} (h : nearAffine a b c d z₀ z₁ F) :
    nearAffine a b c d z₀ z₁ (g.extend F) := by
  intro w hw p hp
  have he : Function.uncurry (view (g.extend F)) =ᶠ[𝓝 (w,p)] Function.uncurry (view F) :=
    (g.fixed (w,p) ⟨hw,hp⟩).fun_comp (phaseFunction F)
  have hd (i j : Bool) : coord i (coord j (view (g.extend F))) w p =
      coord i (coord j (view F)) w p :=
    (coord_eq (coord_eq he j) i).eq_of_nhds
  simp only [hd]
  exact h w hw p hp

end BoxGuard

end Flandrin.OpposingTemporal.Stationary.Local
