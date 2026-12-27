module
public import OpposingRetainedWeylBound
public import OpposingLowCartesianBlock

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped SchwartzMap

variable {K : ℝ}

theorem retained_rescale_mem (hK : 0 < K) (f : PhysicalKernelL2Dot) :
    MemLp (retainedRescale K f) 2 := by
  have hm : Measurable (retainedRescale K f) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold retainedRescale
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [retainedRescale,norm_mul,mul_pow]
  exact ((space_integrable f).comp_mul_left' hK.ne').const_mul _

def retainedRescaleData (hK : 0 < K) (f : PhysicalKernelL2Dot) : PhysicalKernelL2Dot :=
  (retained_rescale_mem hK f).toLp _

theorem retained_rescale_ae (hK : 0 < K) (f : PhysicalKernelL2Dot) :
    (retainedRescaleData hK f : ℝ → ℂ) =ᵐ[volume] retainedRescale K f :=
  (retained_rescale_mem hK f).coeFn_toLp

def retainedDilation (hK : 0 < K) : PhysicalKernelL2Dot →ₗᵢ[ℂ] PhysicalKernelL2Dot where
  toFun := retainedRescaleData hK
  map_add' f v := by
    have hm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hK.ne'
    apply Lp.ext
    filter_upwards [retained_rescale_ae hK (f+v),retained_rescale_ae hK f,retained_rescale_ae hK v,
      Lp.coeFn_add (retainedRescaleData hK f) (retainedRescaleData hK v),
      hm.ae (Lp.coeFn_add f v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    simp only [smul_eq_mul,Pi.add_apply] at h₅
    simp only [retainedRescale,h₅,mul_add]
  map_smul' c f := by
    have hm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hK.ne'
    apply Lp.ext
    filter_upwards [retained_rescale_ae hK (c • f),retained_rescale_ae hK f,
      Lp.coeFn_smul c (retainedRescaleData hK f),
      hm.ae (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
    change retainedRescaleData hK (c • f) x = (c • retainedRescaleData hK f : PhysicalKernelL2Dot) x
    rw [h₁,h₃,Pi.smul_apply,h₂]
    simp only [smul_eq_mul,Pi.smul_apply] at h₄
    simp only [retainedRescale,h₄,smul_eq_mul]
    ring
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖retainedRescaleData hK f‖^2 = ‖f‖^2
    rw [space_sq,space_sq]
    have he : (∫ x, ‖retainedRescaleData hK f x‖^2) = ∫ x, K*‖f (K*x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [retained_rescale_ae hK f] with x hx
      rw [hx,retainedRescale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg K),Real.sq_sqrt hK.le]
    rw [he,integral_const_mul,Measure.integral_comp_mul_left (fun u => ‖f u‖^2),
      abs_of_pos (inv_pos.mpr hK),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]

theorem retained_dilation_test (hK : 0 < K) (f : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport (f:ℝ → ℂ)) :
    retainedDilation hK (f.toLp 2 volume) = (retainedRescaledTest hK f hf).toLp 2 volume := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hK.ne'
  apply Lp.ext
  filter_upwards [retained_rescale_ae hK (f.toLp 2 volume),
    (retainedRescaledTest hK f hf).coeFn_toLp two_ne_zero volume,
    hm.ae (f.coeFn_toLp two_ne_zero volume)] with x h₁ h₂ h₃
  change retainedRescaleData hK (f.toLp 2 volume) x = _
  rw [h₁,h₂,retainedRescale]
  simp only [smul_eq_mul] at h₃
  rw [h₃]
  rfl

#print axioms retained_rescale_mem
#print axioms retained_rescale_ae
#print axioms retained_dilation_test
end Wigner.Opposing.Tube
