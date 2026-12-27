module
public import PhysicalHermiteDiagonal
public import EnergyPush

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Finset Set
open scoped BigOperators ENNReal
noncomputable section
theorem hermite_wigner_phase {d:ℕ} (k:Fin d→ℕ) (x:PhaseX d) :
  wignerPhase (physicalHermite k) (physicalHermite k) x =
    (↑((Real.pi⁻¹)^d):ℂ)*↑(modeWeight k 1 (energies x)) := by
  unfold wignerPhase
  rw [physicalHermite_diagonal]
  rw [Complex.ofReal_mul];rfl
theorem energies_integral {d:ℕ} (H:(Fin d→ℝ)→ℂ) (h:Measurable H) :
  (∫x,H (energies x) ∂phaseVolume d)=(Real.pi:ℂ)^d*∫y,H y ∂radiiAxis d := by
  have he : Measurable (@energies d) := by unfold energies energyOne;fun_prop
  rw [←integral_map he.aemeasurable h.aestronglyMeasurable,map_energies,integral_smul_measure]
  simp [Complex.real_smul]
theorem hermite_radial_test {d:ℕ} (k:Fin d→ℕ) (H:(Fin d→ℝ)→ℂ) (hH:Measurable H) :
  (∫x,H (energies x)*wignerPhase (physicalHermite k) (physicalHermite k) x ∂phaseVolume d)=
  ∫y,H y*↑(modeWeight k 1 y) ∂radiiAxis d := by
  have hm : Measurable (fun y:Fin d→ℝ=> H y*↑(modeWeight k 1 y)) := by
    unfold modeWeight radial laguerre;fun_prop
  simp_rw [hermite_wigner_phase]
  have hr (x:PhaseX d) : H (energies x)*((↑((Real.pi⁻¹)^d):ℂ)*↑(modeWeight k 1 (energies x)))=
      (↑((Real.pi⁻¹)^d):ℂ)*(H (energies x)*↑(modeWeight k 1 (energies x))) := by ring
  simp_rw [hr]
  rw [integral_const_mul,energies_integral (fun y=>H y*↑(modeWeight k 1 y)) hm,←mul_assoc]
  push_cast
  rw [←mul_pow,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_pow,one_mul]
theorem hermite_region_measure {d:ℕ} (k:Fin d→ℕ) (D:Set (Fin d→ℝ)) (hD:MeasurableSet D) :
  (∫x in energies ⁻¹' D,wignerPhase (physicalHermite k) (physicalHermite k) x ∂phaseVolume d)=
  ∫y in D,↑(modeWeight k 1 y) ∂radiiAxis d := by
  classical
  have he : Measurable (@energies d) := by unfold energies energyOne;fun_prop
  rw [←integral_indicator (hD.preimage he),←integral_indicator hD]
  simpa only [Set.indicator_apply,Set.mem_preimage,ite_mul,one_mul,zero_mul] using
    hermite_radial_test k (D.indicator (fun _=>1)) (measurable_const.indicator hD)
#print axioms hermite_radial_test
#print axioms hermite_region_measure
end
end Flandrin