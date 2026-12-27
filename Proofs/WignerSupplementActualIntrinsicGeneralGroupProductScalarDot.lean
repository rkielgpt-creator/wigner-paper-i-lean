module
public import WignerSupplementActualIntrinsicStreetBothReservedDifferencesDot
public import WignerSupplementGeneralStreetBothOrdersOriginalWeightedDot

@[expose] public section

/-! The exact author-native two-variable analytic group scalar
principle and original weighted unitary estimate, now using
the actual intrinsic local-group reserved differences in both
physical coordinate orders. The existing native transfer is
invoked without replacing the actual Haar windows, modulation
characters, dyadic masks, profiles or weighted kernel.
This is the abstract two-axis portion only. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Flandrin.Graph MeasureTheory MeasureTheory.Measure
open scoped ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Exact author-native proposition for arbitrary actual
finite-dimensional real analytic local group charts. No
faithful matrix embedding, supplied rank, scalar operator
bound or extra group structure is assumed. Both physical
coordinate orders are supplied by the actual intrinsic
reserve geometry; their genuine finite Haar windows are
then constructed by the existing scalar receiver. -/
theorem intrinsicActualGeneralGroupProductScalarPrinciple_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) :
    GeneralAnalyticGroupProductScalarPrincipleDot C μ := by
  intro hμ X Y hX hY
  let : μ.IsHaarMeasure := hμ
  let : SigmaFinite μ := inferInstance
  let g := paperStreetActualProductCurveDot X Y false
  have hg : Continuous g := intrinsicStreetActualProductCurve_continuous_dot X Y hX.continuous hY.continuous false
  obtain ⟨hGeom,hGeomSwap⟩ := intrinsicActualStreet_bothReservedDifferences_dot C X Y hX hY
  exact generalStreetBothOrders_from_reserved_differences_dot μ g hg hGeom hGeomSwap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Literal original two-variable weighted unitary estimate.
The actual native transfer keeps the original quantifier
order, all profiles and pair-dependent masks, arbitrary
smooth complex amplitude, both real modulation characters,
and the exact physical vector integrand. The actual intrinsic
geometry, not an assumed scalar proposition, supplies both
ordered unit-amplitude inputs. -/
theorem intrinsicActualGeneralGroupOriginalWeighted_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (π : G→H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v,π (h*k) v=π h (π k v))
    (hπ : ∀ v,Continuous (fun h=>π h v))
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    let g := fun p : ℝ×ℝ=>Y p.2*X p.1*Y p.2
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ J : ℕ→ℝ,∀ A : ℝ×ℝ→ℂ,ContDiff ℝ ∞ A→
      ∃ M : ℝ,0≤M ∧ ∀ r : ℝ,0<r → r ≤ r₀→
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex→ℝ→ℂ),
      (∀ p∈s,PaperDyadicBumpDot J (ψ p)) →
      (∀ p∈s,PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ×ℝ=>paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ×ℝ,paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖≤M*‖u‖ := by
  let : μ.IsHaarMeasure := hμ
  let : SigmaFinite μ := inferInstance
  let g := paperStreetActualProductCurveDot X Y false
  have hg : Continuous g := intrinsicStreetActualProductCurve_continuous_dot X Y hX.continuous hY.continuous false
  obtain ⟨hGeom,hGeomSwap⟩ := intrinsicActualStreet_bothReservedDifferences_dot C X Y hX hY
  exact generalStreetOriginalWeighted_from_reserved_differences_dot μ g hg hGeom hGeomSwap π hmul hπ

#print axioms intrinsicActualGeneralGroupProductScalarPrinciple_dot
#print axioms intrinsicActualGeneralGroupOriginalWeighted_dot
end Wigner.Supplement51.Parametric
