module
public import LocalBandTransfer
public import LocalBandComparison

@[expose] public section

/-! Supplement §5.1, summation on an input band from the scalar
translation estimate, the comparison error, and the logarithmic
differential. The bound is independent of the input energy, the mask,
both character frequencies and the normalized profiles. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set
open scoped ENNReal

theorem local_band_of_generator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
    {d : ℕ} (hd : 0 < d) {r N R M P C L : ℝ} (hr : 0 < r) (hN : 0 < N)
    (F : ℝ → ℝ → E) (hF : MixedLog F (2*r) C) {Q : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (htranslate : ∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ T)
    (U : LocalFamily d) (hU : ∀ w, Continuous (fun p : ℝ × ℝ => U p.1 p.2 w))
    (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v)
    (A : E → FockH d →L[ℝ] PhysicalH d) (hA : ∀ X, ‖A X‖ ≤ Q*‖X‖)
    (hpath : ∀ x y : ℝ, |x| ≤ 2*r → |y| ≤ 2*r →
      ∃ W : ℝ → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d,
        W 0 = π (g (x,y)) ∧ W 1 = U x y ∧
        ∀ t ∈ Icc (0:ℝ) 1, ∀ z, HasDerivAt (fun s => W s (embed hd z))
          (W t (A (F x y) z)) t)
    (hdifferential : ∀ δ y : ℝ, 0 < δ → δ ≤ r → |y| ≤ 2*δ →
      axisShift hd U v δ y N R M)
    (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P) (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (hscalar : ∀ t ⊆ s, ScalarMaskEstimate μ S T g t ψ χ a b r L) :
    ‖∑ p ∈ s, bandPiece U v ψ χ a b r p‖ ≤
      L * √((μ T).toReal/(μ S).toReal) + bandCost P (2*Q*C) R M := by
  have hC := hF.nonneg
  exact local_band_transfer hd hr hN (by positivity : 0 ≤ 2*Q*C) hR hP hL μ S T
    hS hT hS₀ hSfin hTfin π g hmul hπ hg htranslate U hU v hv hband
    (hF.band_difference hd hN hv hband A hQ hA U (comparisonFamily π g) hpath)
    hdifferential a b s ψ χ hψ hχ hscalar

#print axioms local_band_of_generator
end Flandrin.Graph
