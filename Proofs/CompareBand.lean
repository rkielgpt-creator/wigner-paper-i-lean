module
public import CompareExtension
public import LocalBandTransfer

@[expose] public section

/-! Uniform reduction of the physical input-band integral to the
comparison mask. Both character frequencies and the mask are free.
The dimension and the two positive forms are fixed before the cutoff
radius and the numeric loss are chosen. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set Wigner.SupplementPV MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d}

theorem physical_band (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (V : LocalFamily d) (he : Function.uncurry V =ᶠ[𝓝 0] Function.uncurry (comparisonPair P Q))
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧
      ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N → ‖v‖ ≤ 1 → Band N v →
      Continuous (fun p : ℝ × ℝ => V p.1 p.2 v) →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (L : ℝ),
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      (∀ t ⊆ s, ‖∑ p ∈ t, bandPiece V v ψ χ a b r p‖ ≤ L) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤ L + K := by
  have hs : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  obtain ⟨U,hU,hu⟩ := physical_extension hd hs hq
  obtain ⟨ρ,R,M,hρ,hR,_,ha⟩ := ((physical_body hd hs hq).congr hu).axis hp
  obtain ⟨σ,C,hσ,hC,hc⟩ := physical_comparison hd hs hq
  obtain ⟨τ,hτ,hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hu.and he)
  refine ⟨min ρ (min σ τ/2),bandCost A C R M,by positivity,?_⟩
  intro r N v hr hr₀ hN hv hv' hV a b s ψ χ L hψ hχ hl
  have hst : 2*r ≤ min σ τ := by linarith [(le_min_iff.mp hr₀).2]
  have hmatch (x y : ℝ) (hx : |x| ≤ 2*r) (hy : |y| ≤ 2*r) :
      U x y = physicalPair P Q x y ∧ V x y = comparisonPair P Q x y := by
    apply hb (x := (x,y))
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le hx hy).trans (hst.trans (min_le_right _ _))
  have heq : (∑ p ∈ s, bandPiece U v ψ χ a b r p) =
      ∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p :=
    Finset.sum_congr rfl fun p hp' => bandPiece_eq_on hr
      (fun x y hx hy => (hmatch x y hx hy).1) v ψ χ a b p (hψ p hp') (hχ p hp')
  rw [←heq]
  refine band_mask_bound hd hr hN hC hR hA hU hV hv hv' ?_ ?_ a b s hψ hχ hl
  · intro x y hx hy
    have hσ' := hst.trans (min_le_left _ _)
    rw [(hmatch x y hx hy).1,(hmatch x y hx hy).2]
    exact hc _ _ hN hv hv' _ _ (hx.trans hσ') (hy.trans hσ')
  · exact fun δ y hδ hδ' hy =>
      ha δ y N v hδ (hδ'.trans (le_min_iff.mp hr₀).1) hy hN hv hv'

theorem physical_transfer {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (π : G → PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (he : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), π (g p) = comparisonPair P Q p.1 p.2)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧
      ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N → ‖v‖ ≤ 1 → Band N v →
      ∀ (μ : Measure G) (S T : Set G), MeasurableSet S → MeasurableSet T →
      μ S ≠ 0 → μ S ≠ ∞ → μ T ≠ ∞ →
      (∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ T) →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (L : ℝ), 0 ≤ L →
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      (∀ t ⊆ s, ScalarMaskEstimate μ S T g t ψ χ a b r L) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤
        L * √((μ T).toReal/(μ S).toReal) + K := by
  obtain ⟨r₀,K,hr₀,hh⟩ := physical_band hd hp hq (comparisonFamily π g) he A hA
  refine ⟨r₀,K,hr₀,?_⟩
  intro r N v hr hr' hN hv hb μ S T hS hT hS₀ hs ht htr a b s ψ χ L hl hψ hχ hscalar
  refine hh r N v hr hr' hN hv hb ((hπ v).comp hg) a b s ψ χ _ hψ hχ ?_
  intro t hts
  refine (mask_transfer μ S T hS hT hS₀ hs ht π g hmul hπ hg.measurable hr htr
    (fun p hp' => hψ p (hts hp')) (fun p hp' => hχ p (hts hp')) a b L hl
    (hscalar t hts) v).trans ?_
  exact mul_le_of_le_one_right (by positivity) hv

#print axioms physical_band
#print axioms physical_transfer
end Flandrin.Graph
