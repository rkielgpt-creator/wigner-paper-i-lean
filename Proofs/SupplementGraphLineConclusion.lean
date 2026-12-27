module
public import SupplementGraphLineModulate

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

/-- The scalar estimate needed for one specified axis of the opposing
pair. Only the actual rank-one matrix curve and its smooth amplitude
occur. Uniformity is over the compact parameter and the dyadic atoms. -/
def ActualLineEstimate (d : ℕ) (e : ℝ) : Prop :=
  ∃ a R ρ : ℝ, 0 < a ∧ 0 < R ∧ 0 < ρ ∧ ∀ J : ℕ → ℝ, ∃ L : ℝ,
    ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ (m n : ℕ) (ψ : ℕ → ℝ → ℂ),
    (∀ j, StreetBump a J (ψ j)) →
    StreetEstimate Measure.addHaar volume (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      (closedBall (0:ℝ) R) (closedBall 0 (2*R)) volume
      (modeLift e u) id (fun t => lineAmplitude d e u t * lineArray m n ψ t) L

theorem LocalStreetLine.actual (h : LocalStreetLine) (d : ℕ) (e : ℝ) :
    ActualLineEstimate d e := h _ _ (line_surface d e)

set_option maxHeartbeats 700000 in
theorem ActualLineEstimate.odd (d : ℕ) (ε : ℝ) (flip : Bool)
    (h : ActualLineEstimate d (signedShear flip ε)) :
    ScalarOddLine d ε flip := by
  let e := signedShear flip ε
  obtain ⟨J,hJ⟩ := street_normalized
  unfold ActualLineEstimate at h
  obtain ⟨a,R,ρ,ha,hR,hρ,hp⟩ := h
  obtain ⟨L,hL⟩ := hp (shrinkJet a J)
  obtain ⟨v,C,hv,hC,hc⟩ := line_matrix_lift d e (lineCost R L) hρ
  intro α β hα hβ
  refine ⟨min 1 (min (a/4) (min (R/2) (v/2))) * (4*π),by positivity,?_⟩
  intro w hw hu
  refine ⟨C,hC,?_⟩
  intro u hu' N hN n j
  have hr : 0 < w/(4*π) := by positivity
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ((div_le_iff₀ (by positivity : 0 < 4*π)).mpr hu)
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₄
  let K := stripKernel (shearAxis d e) (shearAxis d (-e)) u (oddLeg w N n j)
  have hs (t : ℝ) (ht : K t ≠ 0) : |t| ≤ 2 * (w/(4*π)) :=
    oddLeg_small hN hw n j (left_ne_zero_of_mul ht)
  refine hc u hu' (oddLeg w N n j) (stripKernel_measurable (oddLeg_continuous _ _ _ _))
    (fun t ht => (hs t ht).trans (by linarith)) ?_ α β (hα.trans hβ)
  obtain ⟨m,σ,h₀,h₇,he⟩ := rebase_dyadic hr h₃
  have hK := kernel_line_array d e u he N n j
  rw [hK]
  have ht := hL u hu' m j (shrinkBump σ ∘ normalizedOdd N (w/(4*π)) n)
    (fun p => (hJ N _ hN hr h₁ n p).shrink ha h₀ h₇)
  apply line_modulate ht hR N
  intro t hne
  apply le_trans _ (by linarith : 2*(w/(4*π)) ≤ R)
  apply hs
  unfold K
  rwa [hK]

theorem LocalStreetLine.odd (h : LocalStreetLine) (d : ℕ) (ε : ℝ) (flip : Bool) :
    ScalarOddLine d ε flip :=
  ActualLineEstimate.odd d ε flip (h.actual d (signedShear flip ε))

#print axioms ActualLineEstimate.odd
#print axioms LocalStreetLine.actual
#print axioms LocalStreetLine.odd
end MatrixStreet
end Flandrin.Graph
