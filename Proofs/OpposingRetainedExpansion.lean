module
public import OpposingLowCartesianTotal
public import OpposingRetainedTransfer

@[expose] public section

/-! The fixed physical shear on arbitrary L² inputs. The angular
expansion is an unconditional sum of literal radial Gaussian pairings. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four scaler scaler_four_ae)
open scoped InnerProductSpace Topology

theorem retainedPiTransfer_scaler (f : PhysicalH 4) :
    retainedPiTransfer (scaler 4 one_pos f) = f := by
  apply Lp.ext
  have hm := PiLp.volume_preserving_toLp (Fin 4)
  filter_upwards [Lp.coeFn_compMeasurePreserving (scaler 4 one_pos f) hm,
    hm.quasiMeasurePreserving.ae (scaler_four_ae one_pos f)] with x hx hh
  refine hx.trans (hh.trans ?_)
  simp

theorem retainedPiTransfer_eq (f : Data Four) :
    retainedPiTransfer f = (scaler 4 one_pos).symm f := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    retainedPiTransfer_scaler ((scaler 4 one_pos).symm f)

theorem retained_tensor_scaler (g : TubeAngularL2) (f : Data ℝ) :
    scaler 4 one_pos (retainedPhysicalTensor g f) = cartesianLift g f := by
  rw [retained_physical_tensor_transfer,retainedPiTransfer_eq,
    LinearIsometryEquiv.apply_symm_apply]

def retainedCoeff (x : PhysicalH 4) : HarmonicLabel → Data ℝ :=
  radialCoeff (scaler 4 one_pos x)

theorem retained_expansion (x : PhysicalH 4) :
    HasSum (fun i => retainedPhysicalTensor (harmonicVector i) (retainedCoeff x i)) x := by
  have hs := (cartesian_expansion (scaler 4 one_pos x)).mapL retainedPiTransfer.toContinuousLinearMap
  simpa only [retained_physical_tensor_transfer,retainedCoeff,LinearIsometry.coe_toContinuousLinearMap,
    retainedPiTransfer_scaler] using hs

theorem retained_parseval (x : PhysicalH 4) :
    HasSum (fun i => ‖retainedCoeff x i‖^2) (‖x‖^2) := by
  simpa only [retainedCoeff,LinearIsometryEquiv.norm_map] using cartesian_parseval (scaler 4 one_pos x)

theorem retained_global_expansion (v f : PhysicalH 4) {σ K : ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (e τ t : ℝ) :
    HasSum (fun i : HarmonicLabel => retainedScalarPair (shearB e) σ τ t K (fun _ => 1) i.1
      (retainedRescale K (retainedCoeff v i)) (retainedRescale K (retainedCoeff f i)))
      ⟪v,globalShearFamily 4 e hσ (τ,t) f⟫_ℂ := by
  have hs := (retained_expansion v).inner (𝕜:=ℂ)
    (((globalShearFamily 4 e hσ (τ,t)).continuous.tendsto f).comp (retained_expansion f))
  apply hs.congr'
  apply Filter.Eventually.of_forall
  intro I
  have he := retained_global_finite I Sigma.fst harmonicVector harmonicVector
    (retainedCoeff v) (retainedCoeff f) (fun i _ => harmonicVector_fixed i)
    (fun _ _ _ _ h => harmonicVector_orthonormal.inner_eq_zero h) hσ hK e τ t
  simp only [inner_self_eq_norm_sq_to_K,harmonicVector_orthonormal.norm_eq_one,
    RCLike.ofReal_one,one_pow,mul_one] at he
  exact he

end Wigner.Opposing.Tube
