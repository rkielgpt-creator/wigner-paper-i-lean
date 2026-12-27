module
public import CompareWindows

@[expose] public section

/-! A single symplectic Haar window on both sides of the scalar
inequality suffices. All constants are independent of the energy,
characters, profiles, and the finite mask. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {ρ : ℝ}

theorem ScalarMaskEstimate.shrink {G : Type*} [MeasurableSpace G] [Mul G]
    {μ : Measure G} {S T U : Set G} {g : ℝ × ℝ → G}
    {s : Finset MaskIndex} {ψ χ : MaskIndex → ℝ → ℂ} {a b r L : ℝ}
    (h : ScalarMaskEstimate μ S T g s ψ χ a b r L) (hu : U ⊆ S) :
    ScalarMaskEstimate μ U T g s ψ χ a b r L := by
  intro f hf hs hi
  exact (lintegral_mono' (Measure.restrict_mono hu le_rfl) le_rfl).trans (h f hf hs hi)

def SpScalarMask (P Q : Mat d) (ρ : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r L : ℝ) : Prop :=
  ScalarMaskEstimate Measure.haar (spWindow d ρ) (spWindow d ρ) (comparisonG P Q)
    s ψ χ a b r L

theorem sp_transfer (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (hρ : 0 < ρ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N →
      ‖v‖ ≤ 1 → Band N v →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      (∀ t ⊆ s, SpScalarMask P Q ρ t ψ χ a b r L) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤ C := by
  have hp' : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  obtain ⟨σ,r₀,K,hσ,hr₀,hh⟩ := chart_transfer hd hp hq A hA
  obtain ⟨u,hu,huρ,hm⟩ := spWindow_product d hρ
  obtain ⟨R,hR,hg⟩ := comparisonG_window hp' hq hu
  let δ := min σ u
  have hδ : 0 < δ := lt_min hσ hu
  let S := spWindow d δ
  let T := spWindow d ρ
  have hs : S ⊆ spWindow d u := spWindow_mono (min_le_right _ _)
  have hst : S ⊆ T := hs.trans (spWindow_mono huρ)
  obtain ⟨h₀,hfin⟩ := spWindow_haar d hδ
  let C := L*√((Measure.haar T).toReal/(Measure.haar S).toReal) + K
  refine ⟨min r₀ (R/2),max C 0,by positivity,le_max_right _ _,?_⟩
  intro r N v hr hr' hN hv hb a b s ψ χ hψ hχ hscalar
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  have hr₃ : 2*r ≤ R := by linarith
  refine le_trans (hh (SpGroup d) Subtype.val (comparisonG P Q) continuous_subtypeVal
    r N v hr hr₁ hN hv hb Measure.haar S T (spWindow_compact d δ).measurableSet
    (spWindow_compact d ρ).measurableSet h₀ hfin (spWindow_haar d hρ).2 ?_ ?_
    a b s ψ χ L hL hψ hχ (fun t ht => ScalarMaskEstimate.shrink (hscalar t ht) hst))
    (le_max_left C 0)
  · intro g hg'
    exact ⟨spWindow_mono (min_le_left _ _) hg',g.property⟩
  · intro g hg' z hx hy
    obtain ⟨hz,he⟩ := hg z (hx.trans hr₃) (hy.trans hr₃)
    exact ⟨hm g (hs hg') _ hz,congrArg (g.val * ·) he⟩

#print axioms sp_transfer
end Flandrin.Graph
