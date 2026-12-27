module
public import OpposingRetainedEnergyScale

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.InverseCutoff Wigner.PaperOneTrapasso
open scoped ComplexConjugate

def retainedScalarPair (b σ τ t K : ℝ) (M : ℝ × ℝ → ℂ) (ℓ : ℕ) (v f : ℝ → ℂ) : ℂ :=
  ∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ),
    M (K*U,K*V) * ((4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^2)⁻¹ *
      retainedRadialGaussian b σ τ t K U V ℓ * (conj (v U)*f V)

/-- With a general bounded measurable energy mask, pair the literal
Cartesian Weyl kernel with a projected angular input. -/
theorem retained_weyl_energy_pair {b σ K : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hK : 0 < K)
    (τ t : ℝ) {M : ℝ × ℝ → ℂ} (hM : Measurable M) {B : ℝ} (hB : ∀ p, ‖M p‖ ≤ B)
    (ℓ : ℕ) (h g : TubeAngularL2) {v f : ℝ → ℂ} (hvm : Measurable v) (hfm : Measurable f)
    (hv : MemLp v 2) (hf : MemLp f 2) :
    (∫ x, ∫ y, retainedWeylEntry b (frequency σ τ) t M h (angularZonalProj ℓ g) v f (x,y)) =
      retainedScalarPair b σ τ t K M ℓ (retainedRescale K v) (retainedRescale K f) *
        inner ℂ h (angularZonalProj ℓ g) := by
  have hξ : 0 < (frequency σ τ).re := by simpa [frequency] using hσ
  rw [retained_polar_pair (retained_weyl_integrable hb hξ hM hB _ _ hvm hfm hv hf)]
  simp_rw [retained_weyl_radius]
  rw [retained_scaled_radius hK (fun r => ∫ s : RetainedRadius, retainedWeylRadius b
    (frequency σ τ) t M ℓ h g v f r s ∂Measure.volumeIoiPow 3),
    retainedScalarPair,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro U hU
  dsimp only
  rw [retained_scaled_radius hK (retainedWeylRadius b (frequency σ τ) t M ℓ h g v f
    (Real.sqrt (K*U))),← integral_const_mul,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro V hV
  exact retained_weyl_scaled_factor hK hU hV b σ τ t M ℓ h g v f

/-- Angular tensor data in the actual four scalar positions. -/
def retainedPhysicalTensor (g : TubeAngularL2) (f : PhysicalKernelL2Dot) : PhysicalH 4 :=
  Lp.compMeasurePreserving _ tubeCartesian_measurePreserving (sphericalData g f)

theorem retained_physical_tensor_ae (g : TubeAngularL2) (f : PhysicalKernelL2Dot) :
    ∀ᵐ x, retainedPhysicalTensor g f x = sphericalLift g f (tubeCartesian x) :=
  (Lp.coeFn_compMeasurePreserving (sphericalData g f) tubeCartesian_measurePreserving).trans
    (tubeCartesian_measurePreserving.quasiMeasurePreserving.ae (sphericalData_ae g f))

theorem retained_physical_tensor_norm (g : TubeAngularL2) (f : PhysicalKernelL2Dot) :
    ‖retainedPhysicalTensor g f‖ ≤ ‖g‖*‖f‖ := by
  rw [retainedPhysicalTensor,Lp.norm_compMeasurePreserving]
  exact sphericalData_bound g f

/-- The unmasked case is exactly the physical operator in the
positive-quadrant reduction. The scale K is arbitrary and all
physical constants are retained. -/
theorem retained_global_pair {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (e τ t : ℝ)
    (ℓ : ℕ) (h g : TubeAngularL2) (v f : PhysicalKernelL2Dot) :
    inner ℂ (retainedPhysicalTensor h v)
      (globalShearFamily 4 e hσ (τ,t) (retainedPhysicalTensor (angularZonalProj ℓ g) f)) =
    retainedScalarPair (shearB e) σ τ t K (fun _ => 1) ℓ
      (retainedRescale K v) (retainedRescale K f) * inner ℂ h (angularZonalProj ℓ g) := by
  have hb : 0 < shearB e := paperB_pos e
  rw [← retained_weyl_energy_pair hb hσ hK τ t measurable_const (B:=1) (fun _ => norm_one.le)
    ℓ h g (Lp.stronglyMeasurable v).measurable (Lp.stronglyMeasurable f).measurable
    (Lp.memLp v) (Lp.memLp f)]
  rw [globalShearFamily,dampedShear_exact,ShearVacuum.weyl_kernel]
  apply integral_congr_ae
  filter_upwards [retained_physical_tensor_ae h v] with x hx
  apply integral_congr_ae
  filter_upwards [retained_physical_tensor_ae (angularZonalProj ℓ g) f] with y hy
  rw [hx,hy,retainedWeylEntry,one_mul]
  rfl

#print axioms retained_weyl_energy_pair
#print axioms retained_physical_tensor_ae
#print axioms retained_physical_tensor_norm
#print axioms retained_global_pair
end Wigner.Opposing.Tube
