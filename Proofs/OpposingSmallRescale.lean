module
public import OpposingSmallPhysicalShell

@[expose] public section

/-! Exact changes of variables for the two position cutoffs in §6.9.
The four-dimensional volume factor is R². Each unitary dilation
already supplies one factor of R. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set OpposingGlobal OpposingGlobal.Swap
open scoped ComplexConjugate

variable {R : ℝ}

theorem jac_position_four (hR : 0 < R) : jacSpace (scalePosition 4 hR) = R^2 := by
  have he : (scalePosition 4 hR).toLinearMap =
      √R • (LinearMap.id : Xspace 4 →ₗ[ℝ] Xspace 4) := by
    ext x i
    rfl
  rw [jacSpace,he,LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_pi,
    Fintype.card_fin,abs_of_nonneg (by positivity),show (√R)^4 = ((√R)^2)^2 by ring,
    Real.sq_sqrt hR.le]

theorem scaler_four_ae (hR : 0 < R) (f : PhysicalH 4) :
    ∀ᵐ x ∂volume, scaler 4 hR f x = (R:ℂ) * f ((√R) • x.ofLp) := by
  simpa only [jac_position_four,Real.sqrt_sq hR.le] using scaler_ae hR f

theorem rescale_four (hR : 0 < R) (φ : Xspace 4 → ℂ) :
    (∫ x, φ x) = (R:ℂ)^2 * ∫ x : Cart 4, φ ((√R) • x.ofLp) := by
  have he := (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Xspace 4)).symm.measurableEmbedding
    (fun y => φ (scalePosition 4 hR y))
  change (∫ x : Cart 4, φ ((√R) • x.ofLp)) = ∫ x, φ (scalePosition 4 hR x) at he
  rw [he,spatial_integral,jac_position_four,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_pow,mul_inv_cancel_left₀ (by exact_mod_cast (pow_ne_zero 2 hR.ne'))]

theorem rescale_mask_input (hR : 0 < R) (p : EnergyMask) (f : PhysicalH 4)
    (φ : Xspace 4 → ℂ) :
    (∫ x, φ x * (p.physical 4 (√R)).position f x) =
      (R:ℂ) * ∫ x : Cart 4, scaler 4 hR f x *
        ((p.fn (‖x‖^2):ℂ) * φ ((√R) • x.ofLp)) := by
  rw [rescale_four hR,sq,mul_assoc,← integral_const_mul]
  apply congrArg ((R:ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [scaler_four_ae hR f,
    (PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.ae
      ((spatial_nonsingular (scalePosition 4 hR)).ae
        ((p.physical 4 (√R)).position_ae f))] with x hx hp
  change (p.physical 4 (√R)).position f ((√R) • x.ofLp) =
    ((p.physical 4 (√R)).fn ((√R) • x.ofLp):ℂ) * f ((√R) • x.ofLp) at hp
  rw [hp,hx,p.physical_normalized (Real.sqrt_pos.mpr hR) x]
  ring

theorem rescale_mask_output (hR : 0 < R) (p : EnergyMask) (g : PhysicalH 4)
    (φ : Xspace 4 → ℂ) :
    (∫ x, conj ((p.physical 4 (√R)).position g x) * φ x) =
      (R:ℂ) * ∫ x : Cart 4, conj (scaler 4 hR g x) *
        ((p.fn (‖x‖^2):ℂ) * φ ((√R) • x.ofLp)) := by
  have he := congrArg conj (rescale_mask_input hR p g (fun x => conj (φ x)))
  simp only [← integral_conj,map_mul,Complex.conj_ofReal,Complex.conj_conj] at he
  rw [← he]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

#print axioms jac_position_four
#print axioms rescale_four
#print axioms rescale_mask_input
#print axioms rescale_mask_output
end Flandrin.OpposingCutoff.Small
