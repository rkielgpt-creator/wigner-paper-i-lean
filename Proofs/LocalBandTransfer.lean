module
public import LocalMaskTransfer

@[expose] public section

/-! Supplement §5.1, summation on an input band from the scalar
translation estimate, the comparison error, and the logarithmic
differential. The bound is independent of the input energy, the mask,
both character frequencies and the normalized profiles. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set
open scoped ENNReal

theorem local_band_transfer {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
    {d : ℕ} (hd : 0 < d) {r N R M P C L : ℝ} (hr : 0 < r) (hN : 0 < N)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ ∞) (hTfin : μ T ≠ ∞)
    (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (htranslate : ∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ T)
    (U : LocalFamily d) (hU : ∀ w, Continuous (fun p : ℝ × ℝ => U p.1 p.2 w))
    (v : PhysicalH d) (hv : ‖v‖ ≤ 1) (hband : Band N v)
    (hdiff : ∀ x y : ℝ, |x| ≤ 2*r → |y| ≤ 2*r →
      ‖U x y v - π (g (x,y)) v‖ ≤ C*N*|x| *|y| *(|x|+|y|))
    (hdifferential : ∀ δ y : ℝ, 0 < δ → δ ≤ r → |y| ≤ 2*δ →
      axisShift hd U v δ y N R M)
    (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P) (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (hscalar : ∀ t ⊆ s, ScalarMaskEstimate μ S T g t ψ χ a b r L) :
    ‖∑ p ∈ s, bandPiece U v ψ χ a b r p‖ ≤
      L * √((μ T).toReal/(μ S).toReal) + bandCost P C R M := by
  have hV : Continuous (fun p : ℝ × ℝ => comparisonFamily π g p.1 p.2 v) :=
    (hπ v).comp hg
  refine band_mask_bound hd hr hN hC hR hP hU hV hv hband hdiff hdifferential
    a b s hψ hχ ?_
  intro t ht
  refine (mask_transfer μ S T hS hT hS₀ hSfin hTfin π g hmul hπ hg.measurable hr
    htranslate (fun p hp => hψ p (ht hp)) (fun p hp => hχ p (ht hp))
    a b L hL (hscalar t ht) v).trans ?_
  exact mul_le_of_le_one_right (by positivity) hv

#print axioms local_band_transfer
end Flandrin.Graph
