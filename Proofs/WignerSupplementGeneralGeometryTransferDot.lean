module
public import CompareHaar

@[expose] public section

/-! The checked comparison and Haar-transfer arguments with the geometry
witnesses selected before the profile budgets and scalar constants.
The actual graph, bands, chart, local windows and losses are unchanged. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {ρ : ℝ}

theorem general_physical_band_geometry_first_dot (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (V : LocalFamily d) (he : Function.uncurry V =ᶠ[𝓝 0] Function.uncurry (comparisonPair P Q))
    :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ A : ℝ, 0 ≤ A → ∃ K : ℝ,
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
  refine ⟨min ρ (min σ τ/2),by positivity,?_⟩
  intro A hA
  refine ⟨bandCost A C R M,?_⟩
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

theorem general_chart_transfer_geometry_first_dot (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)  :
    ∃ ρ r₀ : ℝ, 0 < ρ ∧ 0 < r₀ ∧ ∀ A : ℝ, 0 ≤ A → ∃ K : ℝ,
      ∀ (G : Type*) [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
        [BorelSpace G] [Mul G] [Nonempty G] (q : G → Mat d) (g : ℝ × ℝ → G),
      Continuous q → ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N →
      ‖v‖ ≤ 1 → Band N v → ∀ (μ : Measure G) (S T : Set G),
      MeasurableSet S → MeasurableSet T → μ S ≠ 0 → μ S ≠ (⊤ : ENNReal) → μ T ≠ (⊤ : ENNReal) →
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
  obtain ⟨r₀,hr₀,hg⟩ := general_physical_band_geometry_first_dot hd hp hq V he
  refine ⟨ρ,min r₀ (R/2),hρ,by positivity,?_⟩
  intro A hA
  obtain ⟨K,hh⟩ := hg A hA
  refine ⟨K,?_⟩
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

theorem general_sp_transfer_geometry_first_dot (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (hρ : 0 < ρ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ A L : ℝ, 0 ≤ A → 0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r N : ℝ) (v : PhysicalH d), 0 < r → r ≤ r₀ → 0 < N →
      ‖v‖ ≤ 1 → Band N v →
      ∀ (a b : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      (∀ t ⊆ s, SpScalarMask P Q ρ t ψ χ a b r L) →
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p‖ ≤ C := by
  have hp' : P.IsSymm := by simpa [IsSymm] using hp.isHermitian.eq
  obtain ⟨σ,r₀,hσ,hr₀,hChart⟩ := general_chart_transfer_geometry_first_dot hd hp hq
  obtain ⟨u,hu,huρ,hm⟩ := spWindow_product d hρ
  obtain ⟨R,hR,hg⟩ := comparisonG_window hp' hq hu
  let δ := min σ u
  have hδ : 0 < δ := lt_min hσ hu
  let S := spWindow d δ
  let T := spWindow d ρ
  have hs : S ⊆ spWindow d u := spWindow_mono (min_le_right _ _)
  have hst : S ⊆ T := hs.trans (spWindow_mono huρ)
  obtain ⟨h₀,hfin⟩ := spWindow_haar d hδ
  refine ⟨min r₀ (R/2),by positivity,?_⟩
  intro A L hA hL
  obtain ⟨K,hh⟩ := hChart A hA
  let C := L*√((Measure.haar T).toReal/(Measure.haar S).toReal) + K
  refine ⟨max C 0,le_max_right _ _,?_⟩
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


#print axioms general_physical_band_geometry_first_dot
#print axioms general_chart_transfer_geometry_first_dot
#print axioms general_sp_transfer_geometry_first_dot
end Flandrin.Graph
