module
public import WignerSupplementLineGermCanonical
public import WignerSupplementAnalyticFamilySubgroup

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [FiniteDimensional ℝ X]

/-- Supplement Lemma 5.1 for a compact family of analytic germs and a
strongly continuous unitary representation defined near the identity.
A second-countable open subgroup containing the chart handles all small
masks, even if the ambient group has no countable base. -/
theorem supplement51_line_chart_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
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
  obtain ⟨S,ho,hs,hsc⟩ := paper_chart_open_subgroup C
  let : SecondCountableTopology S := hsc
  obtain ⟨B,hc,hd⟩ := paper_subgroup_chart C S ho
  obtain ⟨f,hf,R,hR,he⟩ := paper_family_germ_subgroup C S hs B hc hd K hK g hg
  let V : Set S := (Subtype.val : S → G) ⁻¹' U
  have hV : V ∈ 𝓝 (1:S) := continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
  let σ : S → H ≃ₗᵢ[ℂ] H := fun x => π x
  have hσ : ∀ v, ContinuousOn (fun x => σ x v) V :=
    fun v => (hπ v).comp continuous_subtypeVal.continuousOn (fun _ hx => hx)
  obtain ⟨r₁,hr₁,hV',h⟩ := supplement51_line_germ_local_unitary_canonical B V hV σ
    (fun x hx y hy => hmul x hx y hy) hσ K hK f A hf hA
  let r₀ := min r₁ (R/2)
  have h₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  have h₁ : r₀ ≤ r₁ := min_le_left _ _
  have h₂ : 2*r₀ ≤ R := by linarith [show r₀ ≤ R/2 from min_le_right _ _]
  refine ⟨r₀,h₀,?_,?_⟩
  · intro u hu t ht
    rw [← he u hu t (ht.trans h₂)]
    exact hV' u hu t (by linarith)
  intro J
  obtain ⟨M,hM,hM'⟩ := h J
  refine ⟨M,hM,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hInt := hM' u hu r hr (hrr.trans h₁) s ψ hψ a v
  unfold representationIntegralDot at hInt ⊢
  rw [← lineGerm_mask_eq π (fun t => f u t) (g u) (A u) (he u hu) r hr
    (by linarith) s ψ hψ a v]
  exact hInt

#check supplement51_line_chart_local_unitary
#print axioms supplement51_line_chart_local_unitary

/-- The compact-family assertion of Supplement Lemma 5.1 for a global
unitary representation. Only the original group germs enter the estimate. -/
theorem supplement51_line_chart
    (C : PaperLocalAnalyticGroupChartDot G E)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₀,hr₀,_,h⟩ := supplement51_line_chart_local_unitary C
    Set.univ univ_mem π (fun x _ y _ _ => hmul x y)
    (fun v => (hπ v).continuousOn) K hK g A hg hA
  exact ⟨r₀,hr₀,h⟩

#check supplement51_line_chart
#print axioms supplement51_line_chart
end Wigner.SupplementPV
