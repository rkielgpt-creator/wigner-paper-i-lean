module
public import SupplementGraphStreetProjectionWindow

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet
open scoped Flandrin.Graph.MatrixStreet
scoped instance matrixCompact : LocallyCompactSpace M :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
scoped instance matrixSigma : SigmaCompactSpace M :=
  inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℝ))

/-- The remaining two-parameter result is an ordinary scalar estimate on
six real coordinates. The input and output measures are Lebesgue, up to
an irrelevant common normalization. A point (H,u) in M × ℝ² is sent to
(H F(t),u+t), near (1,0). The localizing windows can be chosen before
the bounds on the normalized test functions. -/
def LocalStreetEuclidean : Prop :=
  ∀ F : ℝ → ℝ → M, RadialControl F →
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ J : ℕ → ℝ, ∃ L : ℝ,
    ∀ (s : Finset MaskIndex) (ι : MaskIndex → MaskIndex), Function.Injective ι →
    ∀ ψ χ : MaskIndex → ℝ → ℂ,
    (∀ p ∈ s, StreetBump a J (ψ p)) → (∀ p ∈ s, StreetBump a J (χ p)) →
    StreetEstimate Measure.addHaar volume (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      (closedBall (0:ℝ × ℝ) R) (closedBall 0 (2*R)) (maskMeasure s)
      (Function.uncurry F ∘ arrayMap s ι) (arrayMap s ι) (arrayKernel s ψ χ) L

theorem matrix_window_meas (r : ℝ) : MeasurableSet (closedBall (1:M) r) :=
  @measurableSet_closedBall M _ _ (inferInstanceAs (OpensMeasurableSpace M)) _ _

theorem matrix_window_pos {r : ℝ} (hr : 0 < r) : Measure.addHaar (closedBall (1:M) r) ≠ 0 :=
  (@measure_closedBall_pos M _ _ Measure.addHaar
    (inferInstanceAs (Measure.IsOpenPosMeasure (Measure.addHaar : Measure M))) _ _ hr).ne'

theorem matrix_window_finite (r : ℝ) : Measure.addHaar (closedBall (1:M) r) ≠ ∞ :=
  @IsCompact.measure_ne_top M _ _ Measure.addHaar
    (inferInstanceAs (IsFiniteMeasureOnCompacts (Measure.addHaar : Measure M)))
    _ (isCompact_closedBall _ _)

#print axioms LocalStreetEuclidean
end MatrixStreet
end Flandrin.Graph
