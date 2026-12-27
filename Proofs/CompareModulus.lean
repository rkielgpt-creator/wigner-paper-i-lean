module
public import CompareScalar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! Right translation of the ambient left Haar measure. Working with
the ratio directly avoids a unimodularity assumption on either group. -/
noncomputable section
namespace Flandrin.Graph
open Filter Set MeasureTheory Wigner.SupplementPV
open scoped Topology ENNReal Pointwise
variable {G Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [T2Space Y]
  (ν : Measure Y) [ν.IsHaarMeasure]

def rightRatio (y : Y) : ℝ≥0∞ :=
  ↑((ν.map (· * y)).haarScalarFactor ν)

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] [T2Space Y] in
theorem rightRatio_pos (y : Y) : 0 < rightRatio ν y := by
  exact ENNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _)

theorem rightRatio_scale (y : Y) :
    ν.map (· * y) = rightRatio ν y • ν := by
  unfold rightRatio
  rw [Measure.coe_nnreal_smul]
  exact Measure.isMulLeftInvariant_eq_smul_of_innerRegular _ _

theorem rightRatio_preimage {W : Set Y} (hw : MeasurableSet W) (y : Y) :
    rightRatio ν y * ν W = ν ((· * y) ⁻¹' W) := by
  rw [← Measure.map_apply (measurable_id'.mul_const y) hw,rightRatio_scale,
    smul_apply,smul_eq_mul]

theorem rightRatio_measurable {W : Set Y} (hw : MeasurableSet W)
    (hw₀ : ν W ≠ 0) (hw₁ : ν W ≠ ∞) : Measurable (rightRatio ν) := by
  let f (y x : Y) := W.indicator (fun _ => (1:ℝ≥0∞)) (x*y)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hw).comp (measurable_snd.mul measurable_fst)
  have he (y : Y) : (∫⁻ x, f y x ∂ν) / ν W = rightRatio ν y := by
    have he' : f y = ((· * y) ⁻¹' W).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x : 1
      by_cases hx : x*y ∈ W
      · exact (indicator_of_mem hx _).trans (indicator_of_mem
          (show x ∈ (· * y) ⁻¹' W from hx) (fun _ => (1:ℝ≥0∞))).symm
      · exact (indicator_of_notMem hx _).trans (indicator_of_notMem
          (show x ∉ (· * y) ⁻¹' W from hx) (fun _ => (1:ℝ≥0∞))).symm
    rw [he',lintegral_indicator (hw.preimage (measurable_id'.mul_const y)),
      setLIntegral_const,one_mul,← rightRatio_preimage ν hw,
      ENNReal.mul_div_cancel_right hw₀ hw₁]
  rw [← funext he]
  exact hf.lintegral_prod_right.div_const _

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) {q : G → Y} {S : Set G}

def windowRatio (q : G → Y) (S : Set G) : ℝ≥0∞ :=
  ∫⁻ h in S, rightRatio ν (q h) ∂μ

theorem windowRatio_bounds {W : Set Y} (hw : IsCompact W)
    (hw₀ : ν W ≠ 0) (hq : Continuous q) (hs : IsCompact S) (hsm : MeasurableSet S)
    (hs₀ : μ S ≠ 0) (hs₁ : μ S ≠ ∞) :
    windowRatio ν μ q S ≠ 0 ∧ windowRatio ν μ q S ≠ ∞ := by
  have hww : ν W ≠ ∞ := hw.measure_ne_top
  have hr := (rightRatio_measurable ν hw.measurableSet hw₀ hww).comp hq.measurable
  constructor
  · apply ne_of_gt
    refine (lintegral_pos_iff_support hr).mpr ?_
    have he : Function.support (rightRatio ν ∘ q) = univ :=
      eq_univ_of_forall fun h => (rightRatio_pos ν (q h)).ne'
    rw [he,Measure.restrict_apply_univ]
    exact pos_iff_ne_zero.mpr hs₀
  let U := W * (q '' S)⁻¹
  have hu : IsCompact U := hw.mul (hs.image hq).inv
  have h : windowRatio ν μ q S * ν W ≤ ν U * μ S := by
    unfold windowRatio
    rw [← lintegral_mul_const' _ _ hww,← setLIntegral_const]
    apply setLIntegral_mono' hsm
    intro g hg
    rw [rightRatio_preimage ν hw.measurableSet]
    apply measure_mono
    intro y hy
    exact ⟨y*q g,hy,(q g)⁻¹,inv_mem_inv.mpr ⟨g,hg,rfl⟩,mul_inv_cancel_right _ _⟩
  intro ht
  rw [ht,ENNReal.top_mul hw₀] at h
  exact ENNReal.mul_ne_top hu.measure_ne_top hs₁ (top_unique h)

#print axioms windowRatio_bounds
end Flandrin.Graph
