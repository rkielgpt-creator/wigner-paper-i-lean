module
public import PhaseMeas
public import Mode
public import Vacuum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set Finset
open scoped ENNReal BigOperators
noncomputable section
def energyOne (x:ℝ×ℝ) : ℝ := x.1^2+x.2^2
def energies {d:ℕ} (x:PhaseX d) (i:Fin d) := energyOne (x i)
theorem map_energy_one : Measure.map energyOne (volume.prod volume) = (NNReal.pi:ℝ≥0∞) • posAxis := by
  have he : (fun z:ℂ=>energyOne (Complex.measurableEquivRealProd z))=(fun z:ℂ=>‖z‖^2) := by
    funext z; rw [Complex.sq_norm]; simp [energyOne,Complex.normSq_apply,pow_two]
  have h := Complex.volume_preserving_equiv_real_prod.map_eq
  change Measure.map Complex.measurableEquivRealProd volume = volume.prod volume at h
  rw [←h,Measure.map_map (by unfold energyOne;fun_prop) Complex.measurableEquivRealProd.measurable]
  rw [show energyOne ∘ Complex.measurableEquivRealProd = (fun z:ℂ=>‖z‖^2) from he,complex_radius_axis]
theorem map_energies (d:ℕ) :
    Measure.map energies (phaseVolume d) = (NNReal.pi:ℝ≥0∞)^d • radiiAxis d := by
  letI : SigmaFinite posAxis := by unfold posAxis;infer_instance
  letI : SigmaFinite ((NNReal.pi:ℝ≥0∞) • posAxis) := by change SigmaFinite (NNReal.pi • posAxis);infer_instance
  letI : SigmaFinite (Measure.map energyOne (volume.prod volume)) := by rw [map_energy_one];infer_instance
  change (Measure.pi (fun _:Fin d=>volume.prod volume)).map (fun x i=>energyOne (x i))=_
  rw [Measure.pi_map_pi (f:=fun _:Fin d=>energyOne) (fun _=>by unfold energyOne;fun_prop)]
  simp_rw [map_energy_one]
  apply Measure.pi_eq
  intro s hs
  simp [radiiAxis,Measure.pi_pi,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
#print axioms map_energy_one
#print axioms map_energies
end
end Flandrin