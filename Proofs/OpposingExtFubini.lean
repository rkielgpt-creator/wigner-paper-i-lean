module
public import OpposingExtTest

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

def exteriorForm (A : Four → Four → ℝ × ℝ → ℂ)
    (P Q : EnergyMask) (f g : OpposingCutoff.Small.Space Four) (z : Four × Four) :=
  exteriorTest P Q f g z * ∫ p, A z.2 z.1 p

theorem exterior_fubini (A : Four → Four → ℝ × ℝ → ℂ)
    (hm : Measurable (fun z : (ℝ × ℝ) × Four × Four => A z.2.2 z.2.1 z.1))
    {W : ℝ × ℝ → ℝ} (hw : Integrable W volume)
    (hW : ∀ᵐ p ∂volume, ∀ X Y, ‖A X Y p‖ ≤ W p * wideDecay X * wideDecay Y)
    (P Q : EnergyMask) (f g : OpposingCutoff.Small.Space Four) :
    Integrable (exteriorForm A P Q f g) (volume.prod volume) ∧
    (∫ p, ∫ Y, ∫ X, exteriorTest P Q f g (Y,X) * A X Y p) =
      ∫ z, exteriorForm A P Q f g z ∂volume.prod volume := by
  let F (p : ℝ × ℝ) (z : Four × Four) := exteriorTest P Q f g z * A z.2 z.1 p
  let ν : Measure (Four × Four) := volume.prod volume
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (hw.mul_prod (wide_major_integrable f g)).mono'
      (((exterior_test_measurable P Q f g).comp measurable_snd).mul hm).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW] with z hz
    exact exterior_test_bound P Q f g (hz z.2.2 z.2.1)
  have he : exteriorForm A P Q f g = fun z => ∫ p, F p z := by
    funext z
    exact (integral_const_mul _ _).symm
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with p hp
  exact (integral_prod (F p) hp).symm

#print axioms exterior_fubini
end Flandrin.OpposingShell
