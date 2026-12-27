module
public import WignerSupplementLocalUnitaryAmplitude

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [LocallyCompactSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Extend the unitary field continuously, keeping the representation law
on a possibly smaller neighborhood. Values of π outside U play no role. -/
theorem localUnitary_extension
    (C : PaperLocalAnalyticGroupChartDot G E) (U : Set G) (hU : U ∈ 𝓝 (1:G))
    (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U) :
    ∃ (ρ : G → H ≃ₗᵢ[ℂ] H) (V : Set G), V ∈ 𝓝 (1:G) ∧ V ⊆ U ∧ EqOn ρ π V ∧
      (∀ v, Continuous (fun h => ρ h v)) ∧
      (∀ x ∈ V, ∀ y ∈ V, x*y ∈ V → ∀ v, ρ (x*y) v = ρ x (ρ y v)) := by
  obtain ⟨φ,hφ,hφU,hId⟩ := localUnitary_clip C hU
  let V := U ∩ {x | φ x = x}
  have he : EqOn (π ∘ φ) π V := fun _ hx => congrArg π hx.2
  refine ⟨π ∘ φ,V,inter_mem hU hId,inter_subset_left,he,
    fun v => (hπ v).comp_continuous hφ hφU,?_⟩
  intro x hx y hy hxy v
  rw [he hxy,he hx,he hy]
  exact hmul x hx.1 y hy.1 hxy.1 v

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Product transfer for a local unitary representation. The common radius
is selected before the derivative budget and every amplitude smooth on
the given ball. We also record that the word stays inside U. -/
theorem paper_symmetric_product_with_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot C μ)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveDot C g₁)
    (h₂ : PaperAnalyticGroupCurveDot C g₂) (D : ℝ) (hD : 0 < D) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ → g p ∈ U) ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ A (Metric.ball 0 D) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  obtain ⟨Y,hY,R,hR,hSq⟩ := paper_curve_half C g₂ h₂
  let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
  have hg : Continuous g :=
    ((hY.continuous.comp continuous_snd).mul (h₁.continuous.comp continuous_fst)).mul
      (hY.continuous.comp continuous_snd)
  have hg₀ : g 0 = 1 := by simp [g,hY.identity,h₁.identity]
  obtain ⟨ρ,V,hV,hVU,he,hρ,hρmul⟩ := localUnitary_extension C U hU π hmul hπ
  obtain ⟨d,hd,hBox⟩ := localUnitary_box g hg hg₀ hV
  obtain ⟨S,T,S',T',hST,hST',h,h'⟩ := hScalar hμ g₁ Y h₁ hY
  have hOrd := localUnitary_ordered μ S T hST ρ g V hV hρmul hρ hg hg₀ h
  have hSwap := localUnitary_ordered μ S' T' hST' ρ (g ∘ Prod.swap) V hV hρmul hρ
    (hg.comp (continuous_snd.prodMk continuous_fst)) hg₀ h'
  obtain ⟨r₁,hr₁,hMain⟩ := localUnitary_original ρ g hρ hg hOrd hSwap
  let r₀ := min (min r₁ d) (min (R/2) (D/4))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have h₀ : r₀ ≤ min r₁ d := min_le_left _ _
  have h₀' : r₀ ≤ min (R/2) (D/4) := min_le_right _ _
  have hNear (p : ℝ × ℝ) (hp : |p.1| ≤ 2*r₀) (hq : |p.2| ≤ 2*r₀) : g p ∈ V :=
    hBox p (by linarith [(le_min_iff.mp h₀).2]) (by linarith [(le_min_iff.mp h₀).2])
  refine ⟨Y,hY,r₀,hr₀,?_,fun p hp hq => hVU (hNear p hp hq),?_⟩
  · intro t ht
    exact hSq t (by linarith [(le_min_iff.mp h₀').1])
  intro J A hA
  obtain ⟨B,hB,hBA⟩ := paperLocalAmplitude_extend_dot A D hD hA
  obtain ⟨M,hM,hBound⟩ := hMain J B hB
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b u
  have hInt := hBound r hr (hrr.trans (le_min_iff.mp h₀).1) s ψ χ hψ hχ a b u
  have hEq : (fun p : ℝ × ℝ =>
      paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) =
      (fun p => paperOriginalArrayKernelDot s r a b ψ χ p • (B p • ρ (g p) u)) := by
    funext p
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp [hz]
    have hp := paperOriginalArrayKernel_support_dot s r a b (paperDyadicBudgetDot J) hr ψ χ
      (fun i hi => (hψ i hi).localBump) (fun i hi => (hχ i hi).localBump) hz
    have hgp := hNear p (by linarith [hp.1]) (by linarith [hp.2])
    rw [he hgp,hBA p (by linarith [hp.1,(le_min_iff.mp h₀').2])
      (by linarith [hp.2,(le_min_iff.mp h₀').2])]
  rw [← hEq] at hInt
  exact hInt

#print axioms localUnitary_extension
#print axioms paper_symmetric_product_with_local_unitary
end Wigner.SupplementPV
