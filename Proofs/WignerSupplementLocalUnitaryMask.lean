module
public import WignerSupplementLocalUnitaryOrbit

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set Filter Metric Flandrin.Graph
open scoped Topology ENNReal

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The uniform ordered mask estimate for a fixed orbit, with all modulations. -/
def LocalUnitaryMaskBound (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (v : H),
      ‖representationIntegralDot (maskMeasure s) π (maskMap s g r)
        (maskKernel s ψ χ a b r) v‖ ≤ M*‖v‖

variable [Group G] [TopologicalSpace G]

/-- A square of free parameters whose image lies in the prescribed neighborhood. -/
theorem localUnitary_box (g : ℝ × ℝ → G) (hg : Continuous g) (h₀ : g 0 = 1)
    {V : Set G} (hV : V ∈ 𝓝 (1:G)) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : ℝ × ℝ, |p.1| ≤ 2*d → |p.2| ≤ 2*d → g p ∈ V := by
  have h : g ⁻¹' V ∈ 𝓝 (0:ℝ × ℝ) := hg.continuousAt.preimage_mem_nhds (by rwa [h₀])
  obtain ⟨D,hD,h'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨D/2,by positivity,?_⟩
  intro p h₁ h₂
  apply h'
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (by linarith) (by linarith)

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Apply the estimate on a translated testing window. The amplitude-free
transfer needs the group law only for three arguments in U. -/
theorem localUnitary_ordered (μ : Measure G) (S T : Set G) (hST : PaperHaarWindowsDot μ S T)
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (U : Set G) (hU : U ∈ 𝓝 (1:G))
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g) (h₀ : g 0 = 1)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g) :
    LocalUnitaryMaskBound π g := by
  obtain ⟨V,ho,hV,hVV⟩ := exists_open_nhds_one_split hU
  have hVU : V ⊆ U := fun x hx => by simpa using hVV x hx 1 hV
  obtain ⟨d,hd,hBox⟩ := localUnitary_box g hg h₀ (ho.mem_nhds hV)
  obtain ⟨c,W,hWS,hW,hW₀,hView⟩ := localUnitary_window hST.measurableS hST.nonzeroS ho hV
  have hWfin : μ W ≠ ∞ := (lt_of_le_of_lt (measure_mono hWS)
    (lt_top_iff_ne_top.mpr hST.finiteS)).ne
  let ρ := fun x : G => π (c*x)
  have hρ (v : H) : Continuous (fun x => ρ x v) :=
    (hπ v).comp (continuous_const.mul continuous_id)
  obtain ⟨r₀,hr₀,htr,h⟩ := hscalar
  refine ⟨min r₀ d,lt_min hr₀ hd,?_⟩
  intro J
  obtain ⟨C,hC,hC'⟩ := h J
  refine ⟨C*√((μ T).toReal/(μ W).toReal),by positivity,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v
  have hr₁ := hrr.trans (min_le_left r₀ d)
  have hr₂ := hrr.trans (min_le_right r₀ d)
  have hψ' : ∀ p ∈ s, LocalBump (ψ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hψ p hp).localBump
  have hχ' : ∀ p ∈ s, LocalBump (χ p) (paperDyadicBudgetDot J) :=
    fun p hp => (hχ p hp).localBump
  have hSmall (z : MaskPoint s) (hz : maskKernel s ψ χ a b r z ≠ 0) :
      |(maskArgs r z.1 z.2).1| ≤ 2*r ∧ |(maskArgs r z.1 z.2).2| ≤ 2*r :=
    maskArgs_small hr z.1 (maskWeight_support (hψ' z.1 z.1.2) (hχ' z.1 z.1.2) a b r hz)
  refine localUnitary_transfer μ (maskMeasure s) π (maskMap s g r) (maskKernel s ψ χ a b r)
    W T hW hST.measurableT hW₀ hWfin hST.finiteT S hWS ρ hρ ?_ ?_ hπ
    (maskMap_measurable s hg.measurable r) (maskKernel_integrable hψ' hχ' a b r)
    C hC (hC' r hr hr₁ s ψ χ hψ hχ a b) v
  · intro x hx
    refine ae_of_all _ fun z hz w => ?_
    have he : maskMap s g r z ∈ V := hBox (maskArgs r z.1 z.2)
      (by linarith [(hSmall z hz).1]) (by linarith [(hSmall z hz).2])
    have hc := hView x hx
    dsimp only [ρ]
    rw [← mul_assoc]
    exact hmul _ (hVU hc) _ (hVU he) (hVV _ hc _ he) w
  · intro x hx
    refine ae_of_all _ fun z hz => ?_
    exact htr x (hWS hx) (maskArgs r z.1 z.2)
      (by linarith [(hSmall z hz).1]) (by linarith [(hSmall z hz).2])

#print axioms LocalUnitaryMaskBound
#print axioms localUnitary_box
#print axioms localUnitary_ordered
end Wigner.SupplementPV
