module
public import SupplementGraphStripWindowData
public import CompareWindows

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ENNReal

def stripGroup (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) := spImage (stripCurve P Q u y)

/-- The scalar right-translation estimate on fixed Haar windows. -/
def StripScalar (P Q : Mat d) (u : ℝ × ℝ) (κ : ℝ → ℂ) (δ ρ C : ℝ) : Prop :=
  ∀ f : SpGroup d → ℂ, Measurable f → Function.support f ⊆ spWindow d ρ →
    localL2MassDot (Measure.haar.restrict (spWindow d ρ)) f ≠ ∞ →
    localL2MassDot (Measure.haar.restrict (spWindow d δ))
      (localScalarTranslationDot volume (stripGroup P Q u) (stripKernel P Q u κ) f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (Measure.haar.restrict (spWindow d ρ)) f

def stripVolume (d : ℕ) (δ ρ : ℝ) :=
  Real.sqrt ((Measure.haar (spWindow d ρ)).toReal / (Measure.haar (spWindow d δ)).toReal)

variable {P Q : Mat d} {u : ℝ × ℝ} {r δ ρ C : ℝ} {π : Mat d → Lift d} {κ : ℝ → ℂ}

theorem StripData.transfer (h : StripData P Q π δ r) (hu : u ∈ sphere (0:ℝ × ℝ) 1)
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hm : ∀ S ∈ spWindow d δ, ∀ T ∈ spWindow d δ, S*T ∈ spWindow d ρ)
    (hκ : Integrable κ) (hs : Function.support κ ⊆ Icc (-r) r)
    (hC : 0 ≤ C) (hscalar : StripScalar P Q u κ δ ρ C) (v : PhysicalH d) :
    ‖∫ y, stripKernel P Q u κ y • stripOrbit P Q u v y‖ ≤
      C * stripVolume d δ ρ * ‖v‖ := by
  have hi := strip_integrable hκ hs v (fun y hy => (h.window u hu y hy).2.2.2.1) (h.orbit hu v)
  refine chart_orbit_transfer Measure.haar volume (fun S : SpGroup d => π S.val)
    (stripGroup P Q u) (stripKernel P Q u κ) (spWindow d δ) (spWindow d ρ)
    (spWindow_compact _ _).measurableSet (spWindow_compact _ _).measurableSet
    (spWindow_haar d hδ).1 (spWindow_haar d hδ).2 (spWindow_haar d hρ).2 v
    (stripOrbit P Q u v) ?_ (fun w => (h.strong w).comp continuous_subtypeVal) hi C hC hscalar
  intro S hS
  refine ae_of_all _ fun y hy => ?_
  have hy' : |y| ≤ r := abs_le.mpr (hs (show κ y ≠ 0 from fun hz =>
    hy (by simp [stripKernel,hz])))
  obtain ⟨hb,ht,_,_,_,_,hπ⟩ := h.window u hu y hy'
  have he : (stripGroup P Q u y).val = stripCurve P Q u y := spImage_val ht
  constructor
  · apply hm _ hS
    change (stripGroup P Q u y).val ∈ closedBall (1:Mat d) δ
    rwa [he]
  · change π (S.val * (stripGroup P Q u y).val) v = _
    rw [he,hπ S.val hS S.property]
    rfl

#print axioms StripData.transfer
end Flandrin.Graph

