module
public import OpposingTemporalEnvelope

@[expose] public section

/-!
All functions of the critical branch are now determined by the physical
phase. Only derivative bounds on the five physical coefficient functions
along that branch are used. The critical-value derivative identities,
the existence of the branch, and its smoothness are conclusions.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

def alongJet {f : ℝ → ℝ → ℝ} (hf : smooth f) (x : ℝ) : TwoJet where
  val := f x
  d := dw f x
  dd := dw (dw f) x
  deriv := fun w => (hf.slice x w).2
  deriv₂ := fun w => (hf.right.slice x w).2

namespace Model

variable {μ M ρ R a b : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

def A (h : Model μ ρ α γ φ) (x w : ℝ) := deriv α (h.z x w)
def C (h : Model μ ρ α γ φ) (x w : ℝ) := deriv γ (h.z x w)
def D (h : Model μ ρ α γ φ) (x w : ℝ) := curvature α γ ρ (h.z x w) (h.t x w) w
def E (h : Model μ ρ α γ φ) (x w : ℝ) := du (du φ) (h.t x w) w
def H (h : Model μ ρ α γ φ) (x w : ℝ) := du (dw φ) (h.t x w) w / ρ^2

theorem smoothA' (h : Model μ ρ α γ φ) : smooth h.A :=
  (smooth_deriv h.smoothA).comp h.smoothZ

theorem smoothC' (h : Model μ ρ α γ φ) : smooth h.C :=
  (smooth_deriv h.smoothC).comp h.smoothZ

theorem smoothD (h : Model μ ρ α γ φ) : smooth h.D :=
  (((smooth_deriv (smooth_deriv h.smoothA)).comp h.smoothZ).mul h.smoothT).add
    ((((smooth_deriv (smooth_deriv h.smoothC)).comp h.smoothZ).mul contDiff_const).mul contDiff_snd)

theorem smoothE (h : Model μ ρ α γ φ) : smooth h.E :=
  h.smoothF.left.left.comp (h.smoothT.prodMk contDiff_snd)

theorem smoothH (h : Model μ ρ α γ φ) : smooth h.H := by
  have h₀ := (h.smoothF.right.left.comp (h.smoothT.prodMk contDiff_snd)).mul
    (contDiff_const (c:=(ρ^2)⁻¹))
  change ContDiff ℝ ∞ (fun q : Plane => du (dw φ) (h.t q.1 q.2) q.2 / ρ^2)
  simp only [div_eq_mul_inv]
  exact h₀

def coefficientBounds (h : Model μ ρ α γ φ) (a b M R : ℝ) :=
  ∀ x ∈ band R, ∀ w ∈ [[a,b]],
    (alongJet h.smoothA' x).bounded M w ∧
    (alongJet h.smoothC' x).bounded M w ∧
    (alongJet h.smoothD x).bounded M w ∧
    (alongJet h.smoothE x).bounded M w ∧
    (alongJet h.smoothH x).bounded M w

def transverse (h : Model μ ρ α γ φ) (a b R : ℝ) :=
  ∀ x ∈ band R, ∀ w ∈ [[a,b]], |h.D x w * h.H x w| ≤ μ^2/2

theorem coefficients_at (h : Model μ ρ α γ φ) (hρ : 0 < ρ) (x w : ℝ) :
    coefficients α γ φ ρ w (h.z x w) (h.t x w)
      (h.A x w) (h.C x w) (h.D x w) (h.E x w) (h.H x w) := by
  refine ⟨(h.smoothA.differentiable (by simp) _).hasDerivAt,
    (h.smoothC.differentiable (by simp) _).hasDerivAt,
    (smooth_deriv h.smoothA).differentiable (by simp) _,
    (smooth_deriv h.smoothC).differentiable (by simp) _,rfl,
    (h.smoothF.left.slice _ _).1,?_⟩
  rw [H,div_mul_cancel₀ _ (by positivity)]
  exact (h.smoothF.right.slice _ _).1

theorem path (h : Model μ ρ α γ φ) (hρ : 0 < ρ)
    (hc : h.coefficientBounds a b M R) (ht : h.transverse a b R) :
    Path a b μ M ρ R α γ φ h.z h.t h.q (dw h.q) (dw (dw h.q)) := by
  refine ⟨h.solves,fun x _ w => ⟨(h.smoothZ.slice x w).1.differentiableAt,
    (h.smoothT.slice x w).1.differentiableAt⟩,fun x _ => h.value_jet a b x,?_⟩
  intro x hx
  refine ⟨mixedJet h.smoothQ x,alongJet h.smoothA' x,alongJet h.smoothC' x,
    alongJet h.smoothD x,alongJet h.smoothE x,alongJet h.smoothH x,?_,
    fun w => h.coefficients_at hρ x w,hc x hx,
    fun w _ => ⟨h.slopeA _,h.slopeC _⟩,fun w hw => ⟨h.small (h.z x w) w,ht x hx w hw⟩⟩
  exact fun w => ⟨(h.smoothQ.slice x w).1,(h.smoothQ.right.slice x w).1,
    (h.smoothQ.right.right.slice x w).1⟩

variable {c d z₀ z₁ N F L p K B G : ℝ} {H₀ : ℝ → ℝ → ℝ → ℂ}

theorem refined (h : Model μ ρ α γ φ)
    (hp : Physical a b c d z₀ z₁ R N F L p ρ (temporalPhase α γ φ ρ) H₀)
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hG : 0 ≤ G) (hM : 0 < M)
    (hc : h.coefficientBounds a b M R) (ht : h.transverse a b R)
    (hf : ∀ s ∈ band R, ∃ U V Q T, Frame a b (box c d z₀ z₁) p K B F G
      (phi (temporalPhase α γ φ ρ) s) (entry H₀) (point h.z h.t s)
      (value α γ φ ρ h.z h.t s) U V Q T)
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H₀) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H₀) f) ≤
      refinedCost a b c d z₀ z₁ R N F K B G ((μ^2/2)/(8*M^2))
        (ratioCost (μ^2/2) (8*M^2)) * √p * ‖f‖ :=
  temporal_branch hp hK hB hG h.pos hM (h.path hp.energyPos hc ht) hf f

#print axioms refined
end Model
end Flandrin.OpposingTemporal.Stationary
