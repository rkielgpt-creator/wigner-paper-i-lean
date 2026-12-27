module
public import CompareMask

@[expose] public section

/-! On a small window of the symplectic group, the scalar translation
estimate gives the actual physical band bound. A continuous coordinate
map permits the scalar input to be taken in any compatible chart. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set Wigner.SupplementPV MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d}

theorem chart_transfer (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm) (A : ℝ) (hA : 0 ≤ A) :
    ∃ ρ r₀ K : ℝ, 0 < ρ ∧ 0 < r₀ ∧
      ∀ (G : Type*) [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
        [BorelSpace G] [Mul G] [Nonempty G] (q : G → Mat d) (g : ℝ × ℝ → G),
      Continuous q → ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N →
      ‖v‖ ≤ 1 → Band N v → ∀ (μ : Measure G) (S T : Set G),
      MeasurableSet S → MeasurableSet T → μ S ≠ 0 → μ S ≠ ∞ → μ T ≠ ∞ →
      (∀ h ∈ S, q h ∈ closedBall 1 ρ ∧ q h ∈ Matrix.symplecticGroup (Fin d) ℝ) →
      (∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r →
        h*g z ∈ T ∧ q (h*g z) = q h * comparisonC P Q z.1 z.2) →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (L : ℝ), 0 ≤ L →
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      (∀ t ⊆ s, ScalarMaskEstimate μ S T g t ψ χ a b r L) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤
        L * √((μ T).toReal/(μ S).toReal) + K := by
  have hp' : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  obtain ⟨π,V,ρ,R,hρ,hR,hπ,hV,he,hm⟩ := chart_intertwines hd hp' hq
  obtain ⟨r₀,K,hr₀,hh⟩ := physical_band hd hp hq V he A hA
  refine ⟨ρ,min r₀ (R/2),K,hρ,by positivity,?_⟩
  intro G _ _ _ _ _ _ q g hq' r N v hr hr' hN hv hb μ S T hS hT hS₀ hs ht hw htr
    a b s ψ χ L hl hψ hχ hscalar
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  have hc : 2*r ≤ R := by linarith
  refine hh r N v hr hr₁ hN hv hb (hV v) a b s ψ χ _ hψ hχ ?_
  intro t hts
  refine (chart_mask_transfer μ S T hS hT hS₀ hs ht (π ∘ q) g V
    (fun w => (hπ w).comp hq') hV hr ?_
    (fun p hp₀ => hψ p (hts hp₀)) (fun p hp₀ => hχ p (hts hp₀)) a b L hl
    (hscalar t hts) v).trans (mul_le_of_le_one_right (by positivity) hv)
  intro u hu z hx hy
  obtain ⟨h₁,h₂⟩ := htr u hu z hx hy
  refine ⟨h₁,fun w => ?_⟩
  rw [Function.comp_apply,h₂,hm _ (hw u hu).1 (hw u hu).2 _ _ (hx.trans hc) (hy.trans hc)]
  rfl

#print axioms chart_transfer
end Flandrin.Graph
