module
public import OpposingTemporalImplicitBounds

@[expose] public section

/-!
The functions below are explicit in the independent variables (z,w).
They are evaluated before solving the scalar critical equation. In
particular the constants used to bound their derivatives do not involve
the frequency parameter or any implicit-function derivatives.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

def reduced (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ z w : ℝ) :=
  -α z + du φ (energyCoord α γ ρ z w) w
def atA (α : ℝ → ℝ) (z _w : ℝ) := deriv α z
def atD (α γ : ℝ → ℝ) (ρ z w : ℝ) :=
  curvature α γ ρ z (energyCoord α γ ρ z w) w
def atE (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ z w : ℝ) :=
  du (du φ) (energyCoord α γ ρ z w) w
def atH (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ z w : ℝ) :=
  du (dw φ) (energyCoord α γ ρ z w) w / ρ^2

def graphBounds (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ D z w : ℝ) :=
  bounded₂ D (reduced α γ φ ρ) z w ∧ bounded₂ D (energyCoord α γ ρ) z w ∧
  bounded₂ D (atA α) z w ∧ bounded₂ D (atA γ) z w ∧ bounded₂ D (atD α γ ρ) z w ∧
  bounded₂ D (atE α γ φ ρ) z w ∧ bounded₂ D (atH α γ φ ρ) z w

def graphConstant (μ D : ℝ) := graphCost (μ/2) D + 2*D*(graphCost (μ/2) D)^2

variable {μ D x w ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem graphConstant.one_le (hm : 0 < μ) (hd : 0 ≤ D) : 1 ≤ graphConstant μ D :=
  (graphCost.one_le (half_pos hm) hd).trans (le_add_of_nonneg_right (by positivity))

namespace Model

theorem reduced_smooth (h : Model μ ρ α γ φ) : smooth (reduced α γ φ ρ) :=
  (h.smoothA.comp contDiff_fst).neg.add
    (h.smoothF.left.comp (h.energy_smooth.prodMk contDiff_snd))

theorem atD_smooth (h : Model μ ρ α γ φ) : smooth (atD α γ ρ) :=
  (((smooth_deriv (smooth_deriv h.smoothA)).comp contDiff_fst).mul h.energy_smooth).add
    ((((smooth_deriv (smooth_deriv h.smoothC)).comp contDiff_fst).mul contDiff_const).mul contDiff_snd)

theorem atE_smooth (h : Model μ ρ α γ φ) : smooth (atE α γ φ ρ) :=
  h.smoothF.left.left.comp (h.energy_smooth.prodMk contDiff_snd)

theorem atH_smooth (h : Model μ ρ α γ φ) : smooth (atH α γ φ ρ) := by
  have h₀ := (h.smoothF.right.left.comp (h.energy_smooth.prodMk contDiff_snd)).mul
    (contDiff_const (c:=(ρ^2)⁻¹))
  change ContDiff ℝ ∞ (fun q : Plane => du (dw φ) (energyCoord α γ ρ q.1 q.2) q.2 / ρ^2)
  simp only [div_eq_mul_inv]
  exact h₀

theorem reduced_slope (h : Model μ ρ α γ φ) (z w : ℝ) :
    du (reduced α γ φ ρ) z w ≤ -(μ/2) := by
  have hs := h.scalar_slope (0,w) z
  simp only [scalarEquation,sub_zero] at hs
  exact hs

theorem smooth_z_slice (h : Model μ ρ α γ φ) (x : ℝ) : ContDiff ℝ ∞ (h.z x) :=
  h.smoothZ.comp (contDiff_const.prodMk contDiff_id)

theorem graph_estimate (h : Model μ ρ α γ φ) (hd : 0 ≤ D)
    (hb : bounded₂ D (reduced α γ φ ρ) (h.z x w) w) :
    ‖tangent (h.z x) w‖ ≤ graphCost (μ/2) D ∧ ‖bending (h.z x) w‖ ≤ graphCost (μ/2) D :=
  implicit_bounds h.reduced_smooth (h.smooth_z_slice x) hd (half_pos h.pos)
    (h.reduced_slope _ _) hb (x:=x) (fun u => (h.solves u).2.1 x)

theorem along_estimate (h : Model μ ρ α γ φ) (hd : 0 ≤ D)
    (hb : bounded₂ D (reduced α γ φ ρ) (h.z x w) w)
    {f : ℝ → ℝ → ℝ} (hf : smooth f) (hf' : bounded₂ D f (h.z x w) w) :
    let g := composeGraph f (h.z x)
    |g w| ≤ graphConstant μ D ∧ |deriv g w| ≤ graphConstant μ D ∧
      |deriv (deriv g) w| ≤ graphConstant μ D := by
  obtain ⟨hv,ha⟩ := h.graph_estimate hd hb
  have hy := graphCost.one_le (half_pos h.pos) hd
  obtain ⟨h₀,h₁,h₂⟩ := graph_bounds hf (h.smooth_z_slice x) hd hy hv ha hf'
  have hl : 2*D*(graphCost (μ/2) D)^2 ≤ graphConstant μ D :=
    le_add_of_nonneg_left (zero_le_one.trans hy)
  exact ⟨h₀.trans hl,h₁.trans hl,h₂.trans hl⟩

theorem speed_estimate (h : Model μ ρ α γ φ) (hd : 0 ≤ D)
    (hb : graphBounds α γ φ ρ D (h.z x w) w) :
    speed (graphConstant μ D) (h.center x) w := by
  obtain ⟨hv,ha⟩ := h.graph_estimate hd hb.1
  obtain ⟨_,ht,ht'⟩ := h.along_estimate hd hb.1 h.energy_smooth hb.2.1
  have he : deriv (h.center x) = fun u => (deriv (h.z x) u,deriv (h.t x) u) := by
    funext u
    exact (HasDerivAt.prodMk (h.smoothZ.slice x u).2 (h.smoothT.slice x u).2).deriv
  have hu : deriv (deriv (h.center x)) w =
      (deriv (deriv (h.z x)) w,deriv (deriv (h.t x)) w) := by
    rw [he]
    exact (HasDerivAt.prodMk (h.smoothZ.right.slice x w).2 (h.smoothT.right.slice x w).2).deriv
  have h₀ := graphConstant.one_le h.pos hd
  have hl : graphCost (μ/2) D ≤ graphConstant μ D := le_add_of_nonneg_right (by positivity)
  have hz := (norm_fst_le (tangent (h.z x) w)).trans (hv.trans hl)
  have hz' := (norm_fst_le (bending (h.z x) w)).trans (ha.trans hl)
  unfold speed velocity acceleration
  rw [hu,he]
  simp only [Prod.norm_def,norm_one,norm_zero,Real.norm_eq_abs,max_le_iff] at hz hz' ⊢
  exact ⟨⟨h₀,hz,ht⟩,zero_le_one.trans h₀,hz',ht'⟩

end Model
end Flandrin.OpposingTemporal.Stationary
