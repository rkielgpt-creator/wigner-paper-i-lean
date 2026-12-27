module
public import SupplementGraphStreetFrequency
public import CompareSign

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator Real

variable {d : ℕ}

open WignerPaperISteinStreet

def streetSurface (F : ℝ → ℝ → M) (z : ℝ × ℝ) :=
  spImage (modeRepeat 1 (F z.1 z.2))

/-- The external two-parameter input. This is the local Haar-window
form of the scalar estimate for analytic right translations on
SL(2,ℝ) × ℝ², with a sufficient factorization of radial control (II.A).
See Stein and Street, arXiv:1105.4589, Definition 3.1, Theorem 8.8 and
Proposition 8.9. The implication below takes this as a hypothesis. -/
def LocalStreetRadon : Prop :=
  ∀ F : ℝ → ℝ → M, RadialControl F →
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ J : ℕ → ℝ, ∃ L : ℝ,
    ∀ (s : Finset MaskIndex) (ι : MaskIndex → MaskIndex), Function.Injective ι →
    ∀ ψ χ : MaskIndex → ℝ → ℂ,
    (∀ p ∈ s, StreetBump a J (ψ p)) → (∀ p ∈ s, StreetBump a J (χ p)) →
    StreetEstimate Measure.haar volume (spWindow 1 ρ) (spWindow 1 ρ)
      (closedBall (0:ℝ × ℝ) R) (closedBall 0 (2*R)) (maskMeasure s)
      (streetSurface F ∘ arrayMap s ι) (arrayMap s ι) (arrayKernel s ψ χ) L

theorem LocalStreetRadon.mode (h : LocalStreetRadon) (e : ℝ) : StreetArrayBound e :=
  h (scaleSurface (symmetric e) (2*π)) ((symmetric_control e).scale (by positivity))

theorem LocalStreetRadon.scalar (h : LocalStreetRadon) (e : ℝ) : modeScalarInput e :=
  (h.mode e).scalar

theorem LocalStreetRadon.profiles (h : LocalStreetRadon) (d : ℕ) (e : ℝ) :
    SpProfileInput (shearAxis d e) (shearAxis d (-e)) ∧
    SpProfileInput (shearAxis d (-e)) (shearAxis d e) :=
  (h.scalar e).both d

#print axioms LocalStreetRadon.profiles
end Flandrin.Graph
