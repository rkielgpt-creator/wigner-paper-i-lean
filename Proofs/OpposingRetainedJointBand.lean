module
public import OpposingRetainedJointIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap

/-- Exact integral with all positive energies retained. This also
applies to the exterior mask and the constant spatial mask. -/
theorem retained_joint_band {e R q l : ℝ} (he : 0 < e) (hR : 0 < R)
    (hq : 0 < q) (hl : 0 < l) (L η u : ℝ) (j ℓ : ℕ)
    {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz) (hχs : HasCompactSupport χ)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) {B : ℝ} (hB : ∀ p, |E p| ≤ B)
    (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    retainedWeylBand e L j χ retainedCut χz retainedShell E R q η l u
      h (angularZonalProj ℓ g) v f =
      (∫ p, retainedJointEntry e L R q η j ℓ χ χz E (retainedRescale (R*q^2) v)
        (retainedRescale (R*q^2) f) p ∂retainedJointMeasure q l u) * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  let K := R*q^2
  let M (p : ℝ × ℝ) := (E (p.1/K,p.2/K):ℂ)
  have hK : 0 < K := by unfold K; positivity
  have hM : Continuous M := by unfold M; fun_prop
  have hMB (p : ℝ × ℝ) : ‖M p‖ ≤ B := by
    rw [show M p = (E (p.1/K,p.2/K):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hB _
  have hb : 0 < shearB e := by unfold shearB; positivity
  have hI := retained_joint_integrable (L:=L) (η:=η) (u:=u)
    (v:=retainedRescale (R*q^2) v) (f:=retainedRescale (R*q^2) f) he hR (mul_pos hq hl) j ℓ hχ hz hχs hE
    (retainedRescaledTest hK v hv).continuous (retainedRescaledTest hK f hf).continuous
    (retained_rescale_compact hK hv) (retained_rescale_compact hK hf)
  rw [retainedWeylBand,retained_joint_fubini hI,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ _
  dsimp only
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [retained_weyl_energy_pair hb (one_div_pos.mpr hR) (show 0 < R*q^2 from hK)
    τ t (M:=fun p => (E (p.1/(R*q^2),p.2/(R*q^2)):ℂ)) hM.measurable hMB
    ℓ h g v.continuous.measurable f.continuous.measurable
    (v.memLp 2 two_ne_zero volume) (f.memLp 2 two_ne_zero volume),← mul_assoc]
  apply congrArg (· * ⟪h,angularZonalProj ℓ g⟫_ℂ)
  rw [retainedScalarPair,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro U _
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro V _
  simp only [mul_div_cancel_left₀ _ (show R*q^2 ≠ 0 from hK.ne'),
    retainedJointEntry,retainedOriginalModeValue,retainedOriginalMask]
  push_cast
  ring

#print axioms retained_joint_band
end Wigner.Opposing.Tube
