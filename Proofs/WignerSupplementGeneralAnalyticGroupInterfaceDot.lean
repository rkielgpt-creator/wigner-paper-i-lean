module
public import WignerSupplementGeneralLocalAmplitudeDot
public import WignerSupplementGeneralAnalyticComparisonDot
public import SupplementGraphStripWindow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! Exact local analytic Lie-group formulation of the scalar
theorem still required for Supplement Lemma 5.1. We specify a
finite-dimensional real local coordinate chart and actual
analytic multiplication and inverse there. The two principles
below are PROP-valued interfaces, not axioms and not proofs.
The subsequent representation bounds genuinely follow from
them, with all profiles, characters and cutoffs literal. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph MeasureTheory Set Filter Metric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local analytic coordinates at the identity of a genuine group.
No nilpotency, dimension-specific matrix form or particular
nondegenerate rank condition is assumed. -/
structure PaperLocalAnalyticGroupChartDot (G E : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  chart : OpenPartialHomeomorph G E
  one_mem : (1:G) ∈ chart.source
  chart_one : chart 1 = 0
  mul_analytic : AnalyticAt ℝ
    (fun p : E × E => chart (chart.symm p.1 * chart.symm p.2)) 0
  inv_analytic : AnalyticAt ℝ (fun x : E => chart ((chart.symm x)⁻¹)) 0

/-- A globally continuous representative of a local analytic curve
through the identity; only its germ at zero is analytic. The
global continuity is harmless by the explicit interval-clipping
extension below. -/
structure PaperAnalyticGroupCurveDot
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) : Prop where
  identity : g 0 = 1
  continuous : Continuous g
  analytic : AnalyticAt ℝ (fun t => C.chart (g t)) 0

theorem paperAnalyticCurve_continuous_extension_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) (R : ℝ)
    (hR : 0 < R) (h₀ : g 0 = 1) (hc : ContinuousOn g (Icc (-R) R))
    (ha : AnalyticAt ℝ (fun t => C.chart (g t)) 0) :
    ∃ g' : ℝ → G, PaperAnalyticGroupCurveDot C g' ∧
      ∀ t : ℝ, |t| ≤ R → g' t = g t := by
  let g' := fun t : ℝ => g (localClipDot R t)
  have hEq (t : ℝ) (ht : |t| ≤ R) : g' t = g t := by
    unfold g'
    rw [localClip_eq_dot (abs_le.mp ht)]
  have hcont : Continuous g' :=
    continuousOn_univ.mp (hc.comp (localClip_continuous_dot R).continuousOn
      (fun t _ => localClip_mem_dot hR.le t))
  have he : (fun t => C.chart (g t)) =ᶠ[𝓝 0] (fun t => C.chart (g' t)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hR] with t ht
    rw [hEq t (by simpa [Metric.mem_closedBall,Real.dist_eq] using ht)]
  exact ⟨g',⟨(hEq 0 (by simpa using hR.le)).trans h₀,hcont,ha.congr he⟩,hEq⟩

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]

/-- Genuine finite-volume Haar windows, used only for the scalar
to representation transfer. Their quantitative choice is made by
the general analytic theorem before profile seminorms. -/
structure PaperHaarWindowsDot (μ : Measure G) (S T : Set G) : Prop where
  measurableS : MeasurableSet S
  measurableT : MeasurableSet T
  nonzeroS : μ S ≠ 0
  finiteS : μ S ≠ (⊤ : ENNReal)
  finiteT : μ T ≠ (⊤ : ENNReal)

/-- The unresolved general two-parameter scalar analytic theorem.
Y is the analytic local half-curve of g₂ in the written lemma:
taking any analytic Y through identity is equivalent to the
local half of the analytic curve Y². The original product is
Y(y) X(x) Y(y), including both scale orderings and arbitrary
pair-dependent separately cancelling smooth bump arrays. -/
def GeneralAnalyticGroupProductScalarPrincipleDot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) : Prop :=
  μ.IsHaarMeasure →
  ∀ X Y : ℝ → G, PaperAnalyticGroupCurveDot C X → PaperAnalyticGroupCurveDot C Y →
    let g := fun p : ℝ × ℝ => Y p.2 * X p.1 * Y p.2
    ∃ S T S' T' : Set G,
      PaperHaarWindowsDot μ S T ∧ PaperHaarWindowsDot μ S' T' ∧
      GeneralOrderedProductScalarInputDot μ S T g ∧
      GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The literal one-variable compact analytic parameter family.
For each parameter value the curve passes through the identity,
and the coordinate map is jointly analytic near (u,0). The
parameter is frozen under translation. -/
structure PaperAnalyticGroupFamilyDot
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X → ℝ → G) : Prop where
  identity : ∀ u ∈ K, g u 0 = 1
  continuous : ∀ u ∈ K, Continuous (g u)
  analytic : ∀ u ∈ K, AnalyticAt ℝ (fun p : X × ℝ => C.chart (g p.1 p.2)) (u,0)
  chartLocal : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:ℝ)), g p.1 p.2 ∈ C.chart.source

/-- The unresolved general scalar estimate for arbitrary compact
analytic parameter families, including a fixed jointly smooth
amplitude and arbitrary real modulation and finite dyadic masks. -/
def GeneralAnalyticGroupLineScalarPrincipleDot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : Prop :=
  μ.IsHaarMeasure →
  ∀ (K : Set X) (g : X → ℝ → G) (A : X → ℝ → ℂ),
    IsCompact K → PaperAnalyticGroupFamilyDot C K g →
    (∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) →
    ∃ S T : Set G, PaperHaarWindowsDot μ S T ∧ GeneralLineScalarInputDot μ S T K g A

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [LocallyCompactSpace G] [T2Space G] in
/-- Conditional literal Lemma 5.1, two-variable portion, for
arbitrary finite-dimensional real analytic local groups. Only the
general analytic scalar proposition is unproved here. -/
theorem general_analytic_symmetric_product_unitary_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot C μ)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (X Y : ℝ → G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    let g := fun p : ℝ × ℝ => Y p.2 * X p.1 * Y p.2
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  let g := fun p : ℝ × ℝ => Y p.2 * X p.1 * Y p.2
  have hg : Continuous g :=
    (((hY.continuous.comp continuous_snd).mul (hX.continuous.comp continuous_fst)).mul
      (hY.continuous.comp continuous_snd))
  obtain ⟨S,T,S',T',hST,hST',h₁,h₂⟩ := hScalar hμ X Y hX hY
  exact general_orbit_original_weighted_norm_dot μ S T S' T'
    hST.measurableS hST.measurableT hST'.measurableS hST'.measurableT
    hST.nonzeroS hST.finiteS hST.finiteT hST'.nonzeroS hST'.finiteS hST'.finiteT
    π g hmul hπ hg h₁ h₂

omit [FiniteDimensional ℝ X] in
/-- The compact parameter set supplies a single local continuity
collar for a jointly smooth amplitude. This is only a continuity
step, not the missing analytic uniform scalar estimate. -/
theorem paperCompactSmoothAmplitude_collar_dot (K : Set X) (hK : IsCompact K)
    (A : X → ℝ → ℂ) (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ K, ContinuousOn (A u) (Icc (-R) R) := by
  let F := Function.uncurry A
  have ha (u : X) (hu : u ∈ K) : ContDiffAt ℝ 1 F (u,0) :=
    (hA u hu).of_le (by simp)
  obtain ⟨R,hR,h⟩ := Flandrin.Graph.compact_tube (p := fun z => ContDiffAt ℝ 1 F z)
    hK (fun u hu => (ha u hu).eventually (by simp))
  refine ⟨R,hR,?_⟩
  intro u hu y hy
  exact ((h u hu y (abs_le.mpr hy)).continuousAt.comp
    (show ContinuousAt (fun t : ℝ => (u,t)) y by fun_prop)).continuousWithinAt

omit [LocallyCompactSpace G] [T2Space G] in
/-- General compact-parametric one-axis transfer with amplitude
regularity only near the parameter set times zero. -/
theorem general_analytic_line_unitary_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : GeneralAnalyticGroupLineScalarPrincipleDot C μ X)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨S,T,hST,r₁,hr₁,htr,h⟩ := hScalar hμ K g A hK hg hA
  obtain ⟨R,hR,hAmp⟩ := paperCompactSmoothAmplitude_collar_dot K hK A hA
  refine ⟨min r₁ (R/2),by positivity,?_⟩
  intro J
  obtain ⟨B,hB,hb⟩ := h J
  let M := B*√((μ T).toReal/(μ S).toReal)
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hR' : 2*r ≤ R := by linarith [hrr.trans (min_le_right r₁ (R/2))]
  refine local_orbit_transfer μ volume π (g u) (generalLineProfileDot r s ψ a (A u))
    S T hST.measurableS hST.measurableT hST.nonzeroS hST.finiteS hST.finiteT hmul ?_
    hπ (hg.continuous u hu).measurable
    (generalLineProfile_integrable_local_dot r R hr hR' s ψ hψ a (A u) (hAmp u hu))
    B hB (hb u hu r hr (hrr.trans (min_le_left _ _)) s ψ hψ a) v
  intro h hh
  exact ae_of_all _ (fun t ht => htr u hu h hh t
    ((generalLineProfile_support_dot r hr s ψ hψ a (A u) ht).trans
      (by linarith [hrr.trans (min_le_left r₁ (R/2))])))

#print axioms paperAnalyticCurve_continuous_extension_dot
#print axioms general_analytic_symmetric_product_unitary_dot
#print axioms paperCompactSmoothAmplitude_collar_dot
#print axioms general_analytic_line_unitary_dot
end Wigner.SupplementPV
