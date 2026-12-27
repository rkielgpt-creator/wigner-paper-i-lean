module
public import CompareModulus

@[expose] public section

/-! Averaging one-dimensional mode translations over the ambient
symplectic group. The same ambient factor occurs on both sides. -/
noncomputable section
namespace Flandrin.Graph
open Filter Set MeasureTheory Wigner.SupplementPV
open scoped Topology ENNReal
variable {G Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [T2Space Y]
  (ν : Measure Y) [ν.IsHaarMeasure] [MeasurableSpace G]
  (μ : Measure G) [SFinite μ] {q : G → Y} {S W : Set Y} {f : Y → ℂ}

theorem window_pullback (hq : Measurable q) (hw : MeasurableSet W)
    (hw₀ : ν W ≠ 0) (hw₁ : ν W ≠ ∞) (hf : Measurable f) (T : Set G) :
    (∫⁻ y, localL2MassDot (μ.restrict T) (fun h => f (y*q h)) ∂ν) =
    windowRatio ν μ q T * localL2MassDot ν f := by
  let F := fun y => ENNReal.ofReal (‖f y‖^2)
  have hF : Measurable F := (hf.norm.pow_const 2).ennreal_ofReal
  have hm : Measurable (fun p : Y × G => F (p.1*q p.2)) :=
    hF.comp (measurable_fst.mul (hq.comp measurable_snd))
  have hr : Measurable (fun h => rightRatio ν (q h)) :=
    (rightRatio_measurable ν hw hw₀ hw₁).comp hq
  change (∫⁻ y, ∫⁻ h in T, F (y*q h) ∂μ ∂ν) =
    (∫⁻ h in T, rightRatio ν (q h) ∂μ) * (∫⁻ y, F y ∂ν)
  rw [lintegral_lintegral_swap (f := fun y h => F (y*q h)) hm.aemeasurable,
    ← lintegral_mul_const _ hr]
  apply lintegral_congr
  intro h
  rw [← lintegral_map hF (measurable_id'.mul_const (q h)),rightRatio_scale,
    lintegral_smul_measure,smul_eq_mul]

omit [LocallyCompactSpace Y] [T2Space Y] [ν.IsHaarMeasure] in
theorem scalar_translation_measurable {X : Type*} [MeasurableSpace X]
    {ξ : Measure X} [SFinite ξ] {g : X → Y} {K : X → ℂ}
    (hg : Measurable g) (hK : Measurable K) (hf : Measurable f) :
    Measurable (localScalarTranslationDot ξ g K f) := by
  have hm : Measurable (fun p : Y × X => K p.2 * f (p.1*g p.2)) :=
    (hK.comp measurable_snd).mul (hf.comp (measurable_fst.mul (hg.comp measurable_snd)))
  exact (StronglyMeasurable.integral_prod_right (f := fun y x => K x * f (y*g x))
    hm.stronglyMeasurable).measurable

#print axioms window_pullback
end Flandrin.Graph
