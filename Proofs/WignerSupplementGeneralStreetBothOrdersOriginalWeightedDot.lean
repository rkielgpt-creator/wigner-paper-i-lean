module
public import WignerSupplementGeneralStreetReservedDifferenceInputDot
public import WignerSupplementGeneralAnalyticGroupInterfaceDot

@[expose] public section

/-! Literal two-order scalar and original weighted unitary
receiver from the two actual geometric reserved differences.
No symmetry between the triangular mask coordinate orders
is used. The native original weighted transfer is invoked,
not reproved. This is conditional on the actual geometry;
the faithful matrix application supplies those inputs
separately. No unrestricted analytic-group scalar theorem
is asserted here. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph MeasureTheory MeasureTheory.Measure
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [SigmaFinite μ] [IsHaarMeasure μ]

/-- Both original finite scalar orders, including their actual
left-Haar windows, from their independent geometric inputs. -/
theorem generalStreetBothOrders_from_reserved_differences_dot
    (g : ℝ×ℝ→G) (hg : Continuous g)
    (hGeom : GeneralStreetReservedDifferenceInputDot g)
    (hGeomSwap : GeneralStreetReservedDifferenceInputDot (g ∘ Prod.swap)) :
    ∃ S T S' T' : Set G,PaperHaarWindowsDot μ S T ∧ PaperHaarWindowsDot μ S' T' ∧
      GeneralOrderedProductScalarInputDot μ S T g ∧
      GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap) := by
  obtain ⟨S,T,hST,hS⟩ := generalStreetScalar_from_reserved_difference_dot μ g hg hGeom
  obtain ⟨S',T',hST',hS'⟩ :=
    generalStreetScalar_from_reserved_difference_dot μ (g ∘ Prod.swap) (hg.comp continuous_swap) hGeomSwap
  exact ⟨S,T,S',T',hST,hST',hS,hS'⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

include μ in
/-- Native author original kernel normalization and arbitrary
smooth complex amplitude transfer, with the actual two ordered
unit-amplitude geometry inputs explicit. All profiles, masks,
real modulation characters and representation vectors are
literal. For the fixed faithful matrix application use
g(p)=Y(p.2) X(p.1) Y(p.2) and the independently constructed
g ∘ Prod.swap geometry, not an abstract symmetry argument. -/
theorem generalStreetOriginalWeighted_from_reserved_differences_dot
    (g : ℝ×ℝ→G) (hg : Continuous g)
    (hGeom : GeneralStreetReservedDifferenceInputDot g)
    (hGeomSwap : GeneralStreetReservedDifferenceInputDot (g ∘ Prod.swap))
    (π : G→H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v,π (h*k) v=π h (π k v))
    (hπ : ∀ v,Continuous (fun h=>π h v)) :
    ∃ r₀ : ℝ, 0<r₀ ∧ ∀ J : ℕ→ℝ,∀ A : ℝ×ℝ→ℂ,ContDiff ℝ ∞ A→
      ∃ M : ℝ,0≤M ∧ ∀ r : ℝ,0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex→ℝ→ℂ),
      (∀ p∈s,PaperDyadicBumpDot J (ψ p)) →
      (∀ p∈s,PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ×ℝ=>paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ×ℝ,paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖≤M*‖u‖ := by
  obtain ⟨S,T,S',T',hST,hST',h₁,h₂⟩ :=
    generalStreetBothOrders_from_reserved_differences_dot μ g hg hGeom hGeomSwap
  exact general_orbit_original_weighted_norm_dot μ S T S' T'
    hST.measurableS hST.measurableT hST'.measurableS hST'.measurableT
    hST.nonzeroS hST.finiteS hST.finiteT hST'.nonzeroS hST'.finiteS hST'.finiteT
    π g hmul hπ hg h₁ h₂

#print axioms generalStreetBothOrders_from_reserved_differences_dot
#print axioms generalStreetOriginalWeighted_from_reserved_differences_dot

end Wigner.SupplementPV
