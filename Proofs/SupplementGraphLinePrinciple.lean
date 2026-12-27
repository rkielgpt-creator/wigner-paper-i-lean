module
public import SupplementGraphLineLift

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ContDiff Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

/-- Analytic local curves with a compact parameter, smooth amplitude, and identity at zero. -/
structure LineSurface (F : ℝ × ℝ → ℝ → M) (B : ℝ × ℝ → ℝ → ℂ) : Prop where
  identity : ∀ u : ℝ × ℝ, u ≠ 0 → F u 0 = 1
  regular : ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ᶠ z in 𝓝 (u,(0:ℝ)),
    AnalyticAt ℝ (Function.uncurry F) z ∧ ContDiffAt ℝ ∞ (Function.uncurry B) z

def lineAmplitude (d : ℕ) (e : ℝ) (u : ℝ × ℝ) (y : ℝ) :=
  (2*(π:ℂ))⁻¹ * (-I) * (stripAmplitude (shearAxis d e) (shearAxis d (-e)) u y : ℂ)

theorem axis_regular (d : ℕ) (e : ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∀ᶠ z in 𝓝 (u,(0:ℝ)),
      IsUnit (denominator (shearAxis d e) (shearAxis d (-e)) z.1 z.2).det := by
  have ht : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (denominator (shearAxis d e) (shearAxis d (-e)) z.1 z.2).det) := by
    unfold denominator pencil mix
    fun_prop
  exact ht.continuousAt.eventually (Units.isOpen.eventually_mem
    (denominator_axis (shearAxis_positive _ _) _ hu))

theorem line_surface (d : ℕ) (e : ℝ) : LineSurface (modeLift e) (lineAmplitude d e) := by
  refine ⟨fun u hu => modeLift_zero e (u := u) hu,?_⟩
  intro u hu
  have hn := sphere_ne_zero hu
  have h : ∀ᶠ z in 𝓝 (u,(0:ℝ)), z.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hn
  filter_upwards [h,axis_regular 1 e hn,axis_regular d e hn] with z hz h₁ hd
  refine ⟨modeLift_analytic hz h₁,?_⟩
  have ht := stripAmplitude_smooth (shearAxis_positive _ _) hz hd
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z ht)

/-- A finite subseries of normalized one-variable dyadic atoms. -/
def lineArray (m n : ℕ) (ψ : ℕ → ℝ → ℂ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, ((scale 1 (m+j) : ℂ)⁻¹ * ψ j (t / scale 1 (m+j)))

/-- The remaining one-variable input is a localized, unmodulated scalar
estimate on five real coordinates, uniform over a compact parameter set. -/
def LocalStreetLine : Prop :=
  ∀ (F : ℝ × ℝ → ℝ → M) (B : ℝ × ℝ → ℝ → ℂ), LineSurface F B →
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ J : ℕ → ℝ, ∃ L : ℝ,
    ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ (m n : ℕ) (ψ : ℕ → ℝ → ℂ),
    (∀ j, StreetBump a J (ψ j)) →
    StreetEstimate Measure.addHaar volume (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      (closedBall (0:ℝ) R) (closedBall 0 (2*R)) volume
      (F u) id (fun t => B u t * lineArray m n ψ t) L

#print axioms line_surface
end MatrixStreet
end Flandrin.Graph
