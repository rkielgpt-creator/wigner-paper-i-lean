module
public import WignerSupplementLocalUnitaryLine
public import WignerSupplementActualIntrinsicChartTopologyDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ X]

/-- Transfer from the unit-amplitude scalar estimate to a local representation
on an arbitrary compact analytic parameter family, with a fixed smooth
amplitude and arbitrary modulation. The transfer is uniform in the parameter. -/
theorem paper_analytic_line_with_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : PaperUnitLineScalarPrinciple C μ X)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ u ∈ K, ∀ t, |t| ≤ 2*r₀ → g u t ∈ U) ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  let : LocallyCompactSpace G := paperLocalAnalyticGroupChart_locallyCompactSpace_dot C
  obtain ⟨ρ,V,hV,hVU,he,hρ,hρmul⟩ := localUnitary_extension C U hU π hmul hπ
  obtain ⟨S,T,hST,h⟩ := hScalar hμ K g hK hg
  have hbound := localUnitary_line_unweighted C μ S T hST V hV ρ hρmul hρ K hK g hg h
  obtain ⟨r₁,hr₁,hMain⟩ := localUnitary_line_amplitude ρ hρ K hK g A
    (fun u hu => (hg.continuous u hu).measurable) hA hbound
  obtain ⟨d,hd,hBox⟩ := oneParamCompactNormedTube_dot K hK (fun p : X × ℝ => g p.1 p.2 ∈ V)
    (fun u hu => (oneParamActualFamily_group_tendsto_dot C g K hg u hu).eventually hV)
  let r₀ := min r₁ (d/2)
  have hr₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  have hNear (u : X) (hu : u ∈ K) (t : ℝ) (ht : |t| ≤ 2*r₀) : g u t ∈ V :=
    hBox u hu t (by rw [Real.norm_eq_abs]; linarith [show r₀ ≤ d/2 from min_le_right _ _])
  refine ⟨r₀,hr₀,fun u hu t ht => hVU (hNear u hu t ht),?_⟩
  intro J
  obtain ⟨M,hM,hM'⟩ := hMain J
  refine ⟨M,hM,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hInt := hM' u hu r hr (hrr.trans (min_le_left _ _)) s ψ hψ a v
  have hEq : (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) =
      (fun t => generalLineProfileDot r s ψ a (A u) t • ρ (g u t) v) := by
    funext t
    by_cases hz : generalLineProfileDot r s ψ a (A u) t = 0
    · simp [hz]
    have ht := generalLineProfile_support_dot r hr s ψ hψ a (A u) hz
    rw [he (hNear u hu t (ht.trans (by linarith)))]
  unfold representationIntegralDot at hInt ⊢
  rw [hEq]
  exact hInt

#check paper_analytic_line_with_local_unitary
#print axioms paper_analytic_line_with_local_unitary
end Wigner.SupplementPV
