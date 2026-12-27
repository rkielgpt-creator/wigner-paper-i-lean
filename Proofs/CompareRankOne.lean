module
public import CompareEmbedding
public import CompareLift

@[expose] public section

/-! One scalar inequality on the rank-one symplectic group controls
the actual comparison operators in every physical dimension. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator Real ENNReal

theorem mode_window (d : ℕ) (e : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u : ℝ, 0 < u ∧ ∀ z : ℝ × ℝ, |z.1| ≤ u → |z.2| ≤ u →
      modeSurface e z ∈ spWindow 1 ρ ∧ diagonalMode d (modeSurface e z) =
        comparisonG (shearAxis d e) (shearAxis d (-e)) z := by
  have ht : Tendsto (fun z => (modeSurface e z).val) (𝓝 0) (𝓝 (1:Mat 1)) := by
    have h := (continuous_subtypeVal.comp (modeSurface_cont e)).tendsto 0
    rw [Function.comp_apply,modeSurface_zero] at h
    exact h
  obtain ⟨u,hu,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((ht.eventually (closedBall_mem_nhds 1 hρ)).and (diagonalMode_eq d e))
  refine ⟨u,hu,fun z hx hy => h ?_⟩
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hx hy

theorem diagonalRatio (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    let C := windowRatio Measure.haar Measure.haar (diagonalMode d) (spWindow 1 σ)
    C ≠ 0 ∧ C ≠ ∞ := by
  obtain ⟨hS,hS'⟩ := spWindow_haar 1 hσ
  exact windowRatio_bounds Measure.haar Measure.haar (spWindow_compact d 1)
    (spWindow_haar d one_pos).1 (diagonalMode_cont d) (spWindow_compact 1 σ)
    (spWindow_compact 1 σ).measurableSet hS hS'

theorem scalar_mode_lift (d : ℕ) (e L : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ (r a b A : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      0 < r → r ≤ r₀ →
      (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      ScalarMaskEstimate Measure.haar (spWindow 1 ρ) (spWindow 1 ρ)
        (modeSurface e) s ψ χ a b r L →
      SpScalarMask (shearAxis d e) (shearAxis d (-e)) 1 s ψ χ a b r C := by
  obtain ⟨σ,hσ,hσρ,hm⟩ := spWindow_product 1 hρ
  obtain ⟨u,hu,hh⟩ := mode_window d e hσ
  obtain ⟨h₁,h₂⟩ := diagonalRatio d hσ
  have h₃ := (diagonalRatio d hρ).2
  have h₄ : ENNReal.ofReal (L^2)+1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  obtain ⟨C,hC,h⟩ := absorb_window h₁ h₂ (ENNReal.mul_ne_top h₄ h₃)
  refine ⟨u/2,C,by positivity,hC,?_⟩
  intro r a b A s ψ χ hr hr' hψ hχ hscalar f hf hsupport _
  have hK : Measurable (maskKernel s ψ χ a b r) :=
    measurable_from_prod_countable_right fun p =>
      (maskWeight_cont (hψ p p.2) (hχ p p.2) a b r).measurable
  have hsmall (x : MaskPoint s) (hx : maskKernel s ψ χ a b r x ≠ 0) :=
    let hz := maskArgs_small hr x.1 (maskWeight_support (hψ x.1 x.1.2)
      (hχ x.1 x.1.2) a b r (z := x.2) hx)
    hh (maskArgs r x.1 x.2) (hz.1.trans (by linarith)) (hz.2.trans (by linarith))
  have hw := (spWindow_compact d 1).measurableSet
  obtain ⟨hw₀,hw₁⟩ := spWindow_haar d one_pos
  have ha := weighted_scalar_lift Measure.haar Measure.haar (diagonalMode_cont d).measurable
    (spWindow_compact 1 ρ).measurableSet (spWindow_compact 1 σ).measurableSet hw hw₀ hw₁
    (modeSurface_cont e).measurable hK hf
    (fun g hg x hx => ⟨hm _ hg _ (hsmall x hx).1,diagonalMode_mul d g _⟩)
    (hscalar.shrink (spWindow_mono hσρ))
  rw [← local_mass_support hw hsupport]
  refine le_trans ?_ (h _ _ ha)
  refine le_trans (lintegral_mono' (Measure.restrict_le_self) le_rfl) ?_
  apply lintegral_mono
  intro y
  dsimp only
  suffices localScalarTranslationDot (maskMeasure s)
      (maskMap s (comparisonG (shearAxis d e) (shearAxis d (-e))) r)
      (maskKernel s ψ χ a b r) f y =
      localScalarTranslationDot (maskMeasure s) (diagonalMode d ∘ maskMap s (modeSurface e) r)
      (maskKernel s ψ χ a b r) f y by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : maskKernel s ψ χ a b r x = 0
  · simp [hx]
  simp only [Function.comp_apply,maskMap,(hsmall x hx).2]

theorem modeScalarInput.profiles {e : ℝ} (h : modeScalarInput e) (d : ℕ) :
    SpProfileInput (shearAxis d e) (shearAxis d (-e)) := by
  obtain ⟨ρ,u,L,hρ,hu,_,hh⟩ := h
  obtain ⟨v,C,hv,hC,hc⟩ := scalar_mode_lift d e L hρ
  obtain ⟨A,_,ha⟩ := normalizedOdd_local
  refine ⟨1,min 1 (min u v),C,one_pos,by positivity,hC,?_⟩
  intro R r hR hr hr' n a b s
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  exact hc r a b A s _ _ hr h₄
    (fun p _ => ha R r hR hr h₁ n p.1)
    (fun p _ => ha R r hR hr h₁ n (p.1+p.2))
    (hh R r hR hr h₃ n a b s)

#print axioms scalar_mode_lift
#print axioms modeScalarInput.profiles
end Flandrin.Graph
