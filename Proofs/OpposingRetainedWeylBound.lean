module
public import OpposingRetainedWeylBand

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Wigner.PaperOneTrapasso
open scoped ComplexConjugate SchwartzMap ContDiff

theorem retained_rescale_compact {K : ℝ} (hK : 0 < K) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (retainedRescale K f) := by
  exact (hf.comp_homeomorph (Homeomorph.mulLeft₀ K hK.ne')).comp_left
    (g:=fun z : ℂ => (Real.sqrt K:ℂ)*z) (mul_zero _)

def retainedRescaledTest {K : ℝ} (hK : 0 < K) (f : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    𝓢(ℝ,ℂ) :=
  (retained_rescale_compact hK hf).toSchwartzMap
    (contDiff_const.mul (f.smooth'.comp (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => K*u))))

theorem retained_rescale_norm {K : ℝ} (hK : 0 < K) (f : 𝓢(ℝ,ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    ‖(retainedRescaledTest hK f hf).toLp 2 volume‖ = ‖f.toLp 2 volume‖ := by
  let F := retainedRescaledTest hK f hf
  rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero,SchwartzMap.toLp_of_ne_zero _ two_ne_zero,
    ← separatedEnergy_norm_toLp_dot (F.memLp 2 two_ne_zero volume),
    ← separatedEnergy_norm_toLp_dot (f.memLp 2 two_ne_zero volume)]
  apply congrArg Real.sqrt
  change (∫ u, ‖(Real.sqrt K:ℂ)*f (K*u)‖^2) = _
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg K),
    Real.sq_sqrt hK.le]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u => ‖f u‖^2),
    abs_of_pos (inv_pos.mpr hK),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]

/-- A mode realization controls the original Cartesian band.
The norm bound is in unscaled physical test data and the angular
inner product, even though K = Rq² changes with the frequency band. -/
theorem retained_weyl_band_bound {e L R q η l u W : ℝ} {j ℓ : ℕ}
    {χTube ζ χz χg : ℝ → ℝ} {E : ℝ × ℝ → ℝ}
    {T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot}
    (hT : RetainedModeRealization e L j ℓ χTube ζ χz χg E R q η l u W T)
    (hE : Continuous E) (hB : ∀ p, |E p| ≤ 1)
    (hS : ∀ U V : ℝ, 0 < U → 0 < V → E (U,V) ≠ 0 → U < W^2 ∧ V < W^2)
    (hR : 0 < R) (hq : 0 < q) (h g : TubeAngularL2)
    (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    ‖retainedWeylBand e L j χTube ζ χz χg E R q η l u h (angularZonalProj ℓ g) v f‖ ≤
      ‖T‖ * (‖v.toLp 2 volume‖*‖f.toLp 2 volume‖*‖inner ℂ h (angularZonalProj ℓ g)‖) := by
  have hK : 0 < R*q^2 := by positivity
  let V := retainedRescaledTest hK v hv
  let F := retainedRescaledTest hK f hf
  have hid := hT F V (retained_rescale_compact hK hf) (retained_rescale_compact hK hv)
  rw [retained_weyl_band_mode e L j ℓ χTube ζ χz χg hE hB hS hR hq η l u h g
    v.continuous f.continuous (v.memLp 2 two_ne_zero volume) (f.memLp 2 two_ne_zero volume)]
  change ‖retainedOriginalModePair e L j ℓ χTube ζ χz χg E R q η l u W
    (separatedConjugateSchwartzDot V (retained_rescale_compact hK hv)) F * _‖ ≤ _
  rw [← hid,norm_mul]
  have hb := (norm_inner_le_norm (𝕜:=ℂ) (V.toLp 2 volume) (T (F.toLp 2 volume))).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
  unfold F V at hb
  rw [retained_rescale_norm,retained_rescale_norm] at hb
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

#print axioms retained_rescale_compact
#print axioms retained_rescale_norm
#print axioms retained_weyl_band_bound
end Wigner.Opposing.Tube
