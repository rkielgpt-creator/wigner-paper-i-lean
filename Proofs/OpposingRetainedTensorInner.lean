module
public import OpposingRetainedDilation

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingShell Flandrin.OpposingTemporal.Stationary.Low
open Wigner.PaperOneTrapasso
open scoped InnerProductSpace ComplexConjugate ENNReal

theorem retained_radial_inner (v f : ℝ → ℂ) :
    (∫ r : RetainedRadius, ⟪radialValue v r,radialValue f r⟫_ℂ ∂Measure.volumeIoiPow 3) =
    ((2*(Real.pi:ℂ)^2)⁻¹) * ∫ u in Ioi (0:ℝ), ⟪v u,f u⟫_ℂ := by
  rw [retained_scaled_radius (K:=1) one_pos (fun r => ⟪radialValue v r,radialValue f r⟫_ℂ),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu0 := mem_Ioi.mp hu
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu0).ne'
  simp only [one_pow,one_mul,RCLike.inner_apply,radialValue,Real.sq_sqrt hu0.le,map_div₀,
    Complex.conj_ofReal]
  push_cast
  field_simp
  rw [← Complex.ofReal_pow,Real.sq_sqrt hu0.le]
  ring

theorem retained_polar_inner (h g : TubeAngularL2) (v f : ℝ → ℂ) :
    (∫ p, ⟪polarValue h v p,polarValue g f p⟫_ℂ ∂polarMeasure) =
      (∫ u in Ioi (0:ℝ), ⟪v u,f u⟫_ℂ) * ⟪h,g⟫_ℂ := by
  have he (p : SphereRadius) : ⟪polarValue h v p,polarValue g f p⟫_ℂ =
      ⟪h p.1,g p.1⟫_ℂ * ⟪radialValue v p.2,radialValue f p.2⟫_ℂ := by
    simp only [polarValue,RCLike.inner_apply,map_mul]
    ring
  simp_rw [he]
  rw [polarMeasure,integral_prod_mul (fun ω => ⟪h ω,g ω⟫_ℂ)
    (fun r : RetainedRadius => ⟪radialValue v r,radialValue f r⟫_ℂ),retained_radial_inner,
    sphere_area_probability_measure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    ← L2.inner_def,Complex.real_smul]
  push_cast
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem retained_tensor_inner (h g : TubeAngularL2) (v f : PhysicalKernelL2Dot)
    (hv : ∀ᵐ u, u ≤ 0 → v u = 0) :
    ⟪retainedPhysicalTensor h v,retainedPhysicalTensor g f⟫_ℂ = ⟪v,f⟫_ℂ * ⟪h,g⟫_ℂ := by
  let U : Data TubeE4 →ₗᵢ[ℂ] PhysicalH 4 :=
    Lp.compMeasurePreservingₗᵢ ℂ _ tubeCartesian_measurePreserving
  have hz : ⟪v,f⟫_ℂ = ∫ u in Ioi (0:ℝ), ⟪v u,f u⟫_ℂ := by
    rw [L2.inner_def,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hv] with u hu
    by_cases h : u ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hu (not_lt.mp h),inner_zero_left]
  refine (U.inner_map_map (sphericalData h v) (sphericalData g f)).trans ?_
  rw [hz,← retained_polar_inner,L2.inner_def]
  have hp : (∫ x, ⟪sphericalData h v x,sphericalData g f x⟫_ℂ) =
      ∫ x, ⟪sphericalLift h v x,sphericalLift g f x⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [sphericalData_ae h v,sphericalData_ae g f] with x hx hy
    rw [hx,hy]
  rw [hp,← polar_preserving.integral_comp (homeomorphUnitSphereProd TubeE4).measurableEmbedding]
  have he := integral_subtype_comap (μ:=volume) (measurableSet_singleton (0:TubeE4)).compl
    (fun x => ⟪sphericalLift h v x,sphericalLift g f x⟫_ℂ)
  rw [restrict_compl_singleton] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg₂ (inner ℂ) (congrFun (sphericalLift_comp h v) x)
    (congrFun (sphericalLift_comp g f) x)

#print axioms retained_radial_inner
#print axioms retained_polar_inner
#print axioms retained_tensor_inner
end Wigner.Opposing.Tube
