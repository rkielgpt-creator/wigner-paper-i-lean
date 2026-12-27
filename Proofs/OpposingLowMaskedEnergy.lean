module
public import OpposingRetainedExpansion
public import OpposingRetainedAssembly

@[expose] public section

/-! Exact fixed-time Gaussian pairing with the two physical spatial cutoffs.
All of the spatial multipliers appear inside the scalar energy integral. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four EnergyMask annularMask diskMask retainedBlock)
open scoped InnerProductSpace Topology ComplexConjugate Real

def retainedEnergyMask (P Q : EnergyMask) (r s : ℝ) (p : ℝ × ℝ) : ℂ :=
  (P.fn (r⁻¹^2*p.1) : ℂ) * (Q.fn (s⁻¹^2*p.2) : ℂ)

theorem retainedEnergyMask_measurable (P Q : EnergyMask) (r s : ℝ) :
    Measurable (retainedEnergyMask P Q r s) := by
  have hp := P.smooth.continuous
  have hq := Q.smooth.continuous
  unfold retainedEnergyMask
  fun_prop

theorem retainedEnergyMask_bound (P Q : EnergyMask) (r s : ℝ) (p : ℝ × ℝ) :
    ‖retainedEnergyMask P Q r s p‖ ≤ 1 := by
  rw [retainedEnergyMask,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (P.unit _).1,abs_of_nonneg (Q.unit _).1]
  exact (mul_le_of_le_one_left (Q.unit _).1 (P.unit _).2).trans (Q.unit _).2

theorem energyMask_physical (P : EnergyMask) (r : ℝ) (x : Fin 4 → ℝ) :
    (P.physical 4 r).fn x = P.fn (r⁻¹^2*‖tubeCartesian x‖^2) := by
  rw [tubeCartesian,LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq]
  simp only [EnergyMask.physical,mul_pow,Finset.mul_sum]

theorem retained_masked_pair {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (e τ t : ℝ)
    (P Q : EnergyMask) (r s : ℝ)
    (ℓ : ℕ) (h g : TubeAngularL2) (v f : Data ℝ) :
    ⟪retainedPhysicalTensor h v,(P.physical 4 r).position
      (globalShearFamily 4 e hσ (τ,t) ((Q.physical 4 s).position
        (retainedPhysicalTensor (angularZonalProj ℓ g) f)))⟫_ℂ =
    retainedScalarPair (shearB e) σ τ t K (retainedEnergyMask P Q r s) ℓ
      (retainedRescale K v) (retainedRescale K f) * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  have hb : 0 < shearB e := paperB_pos e
  rw [← retained_weyl_energy_pair hb hσ hK τ t (retainedEnergyMask_measurable P Q r s)
    (retainedEnergyMask_bound P Q r s) ℓ h g (Lp.stronglyMeasurable v).measurable
    (Lp.stronglyMeasurable f).measurable (Lp.memLp v) (Lp.memLp f)]
  rw [← ContinuousLinearMap.adjoint_inner_left,Cutoff.position_adjoint,
    globalShearFamily,dampedShear_exact,ShearVacuum.weyl_kernel]
  apply integral_congr_ae
  filter_upwards [retained_physical_tensor_ae h v,
    (P.physical 4 r).position_ae (retainedPhysicalTensor h v)] with x hx hp
  apply integral_congr_ae
  filter_upwards [retained_physical_tensor_ae (angularZonalProj ℓ g) f,
    (Q.physical 4 s).position_ae (retainedPhysicalTensor (angularZonalProj ℓ g) f)]
    with y hy hq
  rw [hp,hq,hx,hy,retainedWeylEntry,retainedEnergyMask,energyMask_physical,
    energyMask_physical,map_mul,Complex.conj_ofReal]
  rw [show paperB e = shearB e from rfl,show Shear.dampFreq σ τ = frequency σ τ from rfl]
  ring

end Wigner.Opposing.Tube
