module
public import OpposingTemporalImplicit

@[expose] public section

/-!
Construction of the critical point for a smooth extension of the temporal
phase. The smallness condition is the determinant bound evaluated on the
graph U=(1-c_z ρ² W)/a_z. The required extension need not be small in C⁰.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def energyCoord (α γ : ℝ → ℝ) (ρ z w : ℝ) :=
  (1-deriv γ z*ρ^2*w)/deriv α z
def curvature (α γ : ℝ → ℝ) (ρ z t w : ℝ) :=
  deriv (deriv α) z*t + deriv (deriv γ) z*ρ^2*w
def scalarEquation (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ : ℝ) (q : Plane × ℝ) :=
  -α q.2 + du φ (energyCoord α γ ρ q.2 q.1.2) q.1.2 - q.1.1

structure Model (μ ρ : ℝ) (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < μ
  smoothA : ContDiff ℝ ∞ α
  smoothC : ContDiff ℝ ∞ γ
  smoothF : smooth φ
  slopeA : ∀ z, μ ≤ deriv α z
  slopeC : ∀ z, μ ≤ deriv γ z
  small : ∀ z w,
    |curvature α γ ρ z (energyCoord α γ ρ z w) w *
      du (du φ) (energyCoord α γ ρ z w) w| ≤ μ^2/2

variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem smooth_deriv (h : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (deriv α) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))

theorem Model.nz (h : Model μ ρ α γ φ) (z : ℝ) : deriv α z ≠ 0 :=
  (h.pos.trans_le (h.slopeA z)).ne'

theorem Model.energy_smooth (h : Model μ ρ α γ φ) : smooth (energyCoord α γ ρ) := by
  have ha := smooth_deriv h.smoothA
  have hc := smooth_deriv h.smoothC
  exact (contDiff_const.sub (((hc.comp contDiff_fst).mul contDiff_const).mul contDiff_snd)).div
    (ha.comp contDiff_fst) (fun z => h.nz z.1)

theorem Model.scalar_smooth (h : Model μ ρ α γ φ) :
    ContDiff ℝ ∞ (scalarEquation α γ φ ρ) := by
  have hw : ContDiff ℝ ∞ (fun q : Plane × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have ht := h.energy_smooth.comp (contDiff_snd.prodMk hw)
  exact ((h.smoothA.comp contDiff_snd).neg.add
    (h.smoothF.left.comp (ht.prodMk hw))).sub (contDiff_fst.comp contDiff_fst)

theorem Model.energy_identity (h : Model μ ρ α γ φ) (z w : ℝ) :
    deriv α z*energyCoord α γ ρ z w = 1-deriv γ z*ρ^2*w :=
  mul_div_cancel₀ _ (h.nz z)

theorem Model.energy_deriv (h : Model μ ρ α γ φ) (z w : ℝ) :
    deriv α z * du (energyCoord α γ ρ) z w =
      - curvature α γ ρ z (energyCoord α γ ρ z w) w := by
  have ha := ((smooth_deriv h.smoothA).differentiable (by simp) z).hasDerivAt
  have hc := ((smooth_deriv h.smoothC).differentiable (by simp) z).hasDerivAt
  have hu := (h.energy_smooth.slice z w).1
  have ht := ha.fun_mul hu
  have he : (fun x => deriv α x*energyCoord α γ ρ x w) =
      fun x => 1-deriv γ x*ρ^2*w := funext fun x => h.energy_identity x w
  rw [he] at ht
  have eq := ht.unique (((hc.mul_const (ρ^2)).mul_const w).const_sub 1)
  unfold curvature
  linarith only [eq]

theorem Model.scalar_slope (h : Model μ ρ α γ φ) (p : Plane) (z : ℝ) :
    deriv (fun t => scalarEquation α γ φ ρ (p,t)) z ≤ -(μ/2) := by
  have ha := (h.smoothA.differentiable (by simp) z).hasDerivAt
  have hu := (h.energy_smooth.slice z p.2).1
  have hf := (h.smoothF.left.slice (energyCoord α γ ρ z p.2) p.2).1
  have hd := (ha.neg.add (hf.comp z hu)).sub_const p.1
  have he : deriv (fun t => scalarEquation α γ φ ρ (p,t)) z =
      -deriv α z + du (du φ) (energyCoord α γ ρ z p.2) p.2 * du (energyCoord α γ ρ) z p.2 :=
    hd.deriv
  rw [he]
  have h₀ := h.pos.trans_le (h.slopeA z)
  apply le_of_mul_le_mul_left _ h₀
  have h₁ := congrArg (fun d => d * du (du φ) (energyCoord α γ ρ z p.2) p.2)
    (h.energy_deriv z p.2)
  have h₂ := (abs_le.mp (h.small z p.2)).1
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left (h.slopeA z) h₀.le,
    mul_le_mul_of_nonneg_left (h.slopeA z) h.pos.le]

theorem Model.root (h : Model μ ρ α γ φ) :
    ∃ z : ℝ → ℝ → ℝ, smooth z ∧ ∀ x w,
      scalarEquation α γ φ ρ ((x,w),z x w) = 0 ∧
      ∀ t, scalarEquation α γ φ ρ ((x,w),t) = 0 → t = z x w := by
  obtain ⟨g,hg,he⟩ := implicit_root (half_pos h.pos) h.scalar_smooth h.scalar_slope
  exact ⟨Function.curry g,hg,fun x w => he (x,w)⟩

#print axioms Model.root
end Flandrin.OpposingTemporal.Stationary
