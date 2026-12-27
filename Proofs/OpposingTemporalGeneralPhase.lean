module
public import OpposingTemporalBoth

@[expose] public section

/-!
Coordinate derivatives of a general smooth phase. The Fourier term
changes the first derivative in the output coordinate by a constant,
so no second derivative changes.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

def view (Θ : ℝ → ℝ → ℝ → ℝ) : RealFamily := fun w z => Θ z.1 w z.2
abbrev RegularFamily (P : RealFamily) := ContDiff ℝ ∞ (Function.uncurry P)
def coord (i : Bool) (P : RealFamily) : RealFamily :=
  fun w z => fderiv ℝ (Function.uncurry P) (w,z) (0,axis i)

variable {P : RealFamily} {Θ : ℝ → ℝ → ℝ → ℝ}

theorem coord.smooth (h : RegularFamily P) (i : Bool) : RegularFamily (coord i P) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem RegularFamily.slice (h : RegularFamily P) (w : ℝ) : ContDiff ℝ ∞ (P w) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem coord.grad_eq (h : RegularFamily P) (i : Bool) (w : ℝ) :
    grad (P w) i = coord i P w := by
  funext z
  have hg : HasFDerivAt (fun z : Plane => (w,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) z :=
    (hasFDerivAt_const (𝕜:=ℝ) w z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  have hd := ((h.differentiable (by simp)) (w,z)).hasFDerivAt.comp z hg
  have he : fderiv ℝ (P w) z = _ := hd.fderiv
  rw [grad,he]
  rfl

theorem coord.first (h : RegularFamily P) (w z t : ℝ) :
    HasDerivAt (fun u => P w (u,t)) (coord true P w (z,t)) z := by
  rw [← coord.grad_eq h]
  exact (((h.slice w).differentiable (by simp)) (z,t)).hasFDerivAt.comp_hasDerivAt z
    (HasDerivAt.prodMk (hasDerivAt_id' z) (hasDerivAt_const z t))

theorem coord.second (h : RegularFamily P) (w z t : ℝ) :
    HasDerivAt (fun u => P w (z,u)) (coord false P w (z,t)) t := by
  rw [← coord.grad_eq h]
  exact (((h.slice w).differentiable (by simp)) (z,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))

theorem phi_diff (h : RegularFamily (view Θ)) (x w : ℝ) :
    Differentiable ℝ (phi Θ x w) :=
  ((h.slice w).differentiable (by simp)).sub (differentiable_snd.const_mul x)

theorem phi_grad (h : RegularFamily (view Θ)) (i : Bool) (x w : ℝ) (z : Plane) :
    grad (phi Θ x w) i z = coord i (view Θ) w z - x * (axis i).2 := by
  have hf := ((h.slice w).differentiable (by simp)) z
  have hg : DifferentiableAt ℝ Prod.snd z := differentiableAt_snd
  have he : fderiv ℝ (phi Θ x w) z = _ := fderiv_sub hf (hg.const_mul x)
  rw [grad,he,← coord.grad_eq h]
  simp [grad,fderiv_const_mul hg]
  have hs : fderiv ℝ Prod.snd z = ContinuousLinearMap.snd ℝ ℝ ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [hs]
  rfl

def generalGradient (Θ : ℝ → ℝ → ℝ → ℝ) (i : Bool) (x : ℝ) : Family :=
  fun w => component (grad (phi Θ x w) i)

theorem gradient_parametric (h : RegularFamily (view Θ)) (i : Bool) :
    Parametric (generalGradient Θ i) := by
  have hd := (coord.smooth h i).comp (contDiff_snd (E:=ℝ) (F:=ℝ × Plane))
  have hr : ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => grad (phi Θ q.1 q.2.1) i q.2.2) := by
    simp only [phi_grad h]
    exact hd.sub (contDiff_fst.mul contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp hr

theorem regular_general (h : RegularFamily (view Θ)) {S : Set Plane} (hs : IsCompact S)
    (R a b : ℝ) (n : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular S B n (phi Θ x w) := by
  obtain ⟨U,hu,hU⟩ := (gradient_parametric h true).ordinary R a b hs n
  obtain ⟨V,_,hV⟩ := (gradient_parametric h false).ordinary R a b hs n
  refine ⟨max U V,hu.trans (le_max_left _ _),fun x hx w hw => ⟨phi_diff h x w,?_⟩⟩
  rintro (_|_)
  · exact ((hV x hx w hw).increase (le_max_right _ _)).jet ((gradient_parametric h false).fixed x)
  · exact ((hU x hx w hw).increase (le_max_left _ _)).jet ((gradient_parametric h true).fixed x)

end Flandrin.OpposingTemporal.Stationary
