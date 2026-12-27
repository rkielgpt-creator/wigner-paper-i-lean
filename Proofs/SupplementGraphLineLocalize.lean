module
public import SupplementGraphLineOrbit

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

theorem LineScalar.localize {ρ δ L : ℝ} {g h : ℝ → M} {K : ℝ → ℂ}
    (hh : LineScalar Measure.addHaar (closedBall (1:M) ρ) (closedBall (1:M) ρ) g K L)
    (hd : δ ≤ ρ) (he : ∀ x : ℝ, K x ≠ 0 → h x = g x) :
    LineScalar Measure.addHaar (closedBall (1:M) δ) (closedBall (1:M) ρ) h K L := by
  intro f hf ht hi
  refine le_trans ?_ (hh _ hf ht hi)
  refine le_trans (lintegral_mono' (Measure.restrict_mono (closedBall_subset_closedBall hd) le_rfl)
    le_rfl) ?_
  apply lintegral_mono
  intro y
  dsimp only
  suffices localScalarTranslationDot volume h K f y = localScalarTranslationDot volume g K f y
      by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : K x = 0
  · simp [hx]
  rw [he x hx]

theorem modeLift_extension (e : ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) {v : ℝ} (hv : 0 < v)
    (hi : ∀ y : ℝ, |y| ≤ v →
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    ∃ g : ℝ → M, Measurable g ∧ ∀ y : ℝ, |y| ≤ v → g y = modeLift e u y := by
  let p (y : ℝ) := max (-v) (min v y)
  have hc : ContinuousOn (modeLift e u) (Icc (-v) v) := by
    intro y hy
    exact ((modeLift_analytic hu (hi y (abs_le.mpr hy))).continuousAt.comp
      (f := fun t : ℝ => (u,t)) (x := y)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have ht : Continuous p := by unfold p;fun_prop
  have hx : ∀ y, p y ∈ Icc (-v) v := fun y =>
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨modeLift e u ∘ p,(hc.comp_continuous ht hx).measurable,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rw [Function.comp_apply,show p y = y by simp [p,min_eq_right h₂,max_eq_right h₁]]

theorem line_window_mass (q : M → SpGroup d) (hq : Continuous q) {ρ : ℝ} (hr : 0 < ρ) :
    let C := windowRatio Measure.haar Measure.addHaar q (closedBall (1:M) ρ)
    C ≠ 0 ∧ C ≠ ∞ :=
  windowRatio_bounds Measure.haar Measure.addHaar (spWindow_compact d 1)
    (spWindow_haar d one_pos).1 hq (isCompact_closedBall _ _)
    (matrix_window_meas _) (matrix_window_pos hr) (matrix_window_finite _)

#print axioms modeLift_extension
end MatrixStreet
end Flandrin.Graph
