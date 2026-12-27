module
public import FamilyRamp

@[expose] public section

/-!
Joint measurability of the Radon representative yields measurability in
the angle after integrating the physical wave product over the line.
This uses no measurable selection of analytic charts or endpoints.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Wigner.Fock Real MeasureTheory Filter Set Topology
open scoped SchwartzMap

theorem measurable_radon_joint {a : ℂ → ℂ} (ha : StronglyMeasurable a) :
    StronglyMeasurable (fun y : ℝ × ℝ => radonSlice a y.1 y.2) := by
  have hr : Continuous (fun y : (ℝ × ℝ) × ℝ => ray y.1.1 y.1.2 y.2) := by
    unfold ray coordinate
    exact ((continuous_circleMap 0 1).comp (continuous_fst.comp continuous_fst)).mul
      ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  exact StronglyMeasurable.integral_prod_right
    (f := fun y : ℝ × ℝ => fun p : ℝ => a (ray y.1 y.2 p))
    (ha.comp_measurable hr.measurable)

private theorem project_joint {L : ℝ → ℝ → ℂ}
    (hc : StronglyMeasurable (fun y : ℝ × ℝ => L y.1 y.2)) :
    StronglyMeasurable (fun y : (ℝ × ℝ) × ℝ => L y.1.1 y.2) :=
  hc.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem measurable_chordSlice_joint {K : Set ℂ} (hk : MeasurableSet K) :
    StronglyMeasurable (fun y : (ℝ × ℝ) × ℝ => chordSlice K y.1.1 y.2) := by
  unfold chordSlice
  apply project_joint
  apply measurable_radon_joint
  exact stronglyMeasurable_const.indicator hk

theorem measurable_chordRamp_joint {K : Set ℂ} (hk : MeasurableSet K) (s : ℝ) :
    StronglyMeasurable (fun y : ℝ × ℝ => chordRamp s K y.1 y.2) := by
  unfold chordRamp
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry
  refine (measurable_chordSlice_joint hk).mul ?_
  apply Measurable.stronglyMeasurable
  apply Measurable.complex_ofReal
  fun_prop

theorem measurable_chord_pair {K : Set ℂ} (hk : MeasurableSet K) {h : ℝ} (hh : 0 < h)
    (f g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    StronglyMeasurable (fun t : ℝ => ∫ x : ℝ,
      (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) * rotatedProduct hh t f g x) := by
  let P := radonSlice (wignerLp h (f.toLp 2) (g.toLp 2))
  let A (t x : ℝ) := 1 - (2 : ℂ)⁻¹ * chordRamp s K t x
  have he (t : ℝ) : (∫ x : ℝ, (1 - (2 : ℂ)⁻¹ * chordRamp s K t x) *
      rotatedProduct hh t f g x) = ∫ x : ℝ, A t x * P t x := by
    have hP : P t =ᵐ[volume] rotatedProduct hh t f g := rotated_marginal hh t f g
    apply integral_congr_ae
    filter_upwards [hP] with x hx
    exact congrArg (fun z => A t x * z) hx.symm
  simp_rw [he]
  have hA : StronglyMeasurable (fun y : ℝ × ℝ => A y.1 y.2) :=
    stronglyMeasurable_const.sub
      (stronglyMeasurable_const.mul (measurable_chordRamp_joint hk s))
  have hP : StronglyMeasurable (fun y : ℝ × ℝ => P y.1 y.2) :=
    measurable_radon_joint (wignerLp_continuous hh _ _).stronglyMeasurable
  exact StronglyMeasurable.integral_prod_right (f := fun t x => A t x * P t x) (hA.mul hP)

#print axioms measurable_radon_joint
#print axioms measurable_chordRamp_joint
#print axioms measurable_chord_pair
end Wigner.Strip.Interior
