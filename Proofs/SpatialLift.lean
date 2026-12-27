module
public import Spatial
public import Weyl

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
theorem spatial_nonsingular {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) : QuasiMeasurePreserving A volume volume := by
  refine ⟨A.toContinuousLinearEquiv.continuous.measurable.aemeasurable,?_⟩
  rw [spatial_map]; exact Measure.smul_absolutelyContinuous
theorem spatial_mem {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (g:PhysicalH d) : MemLp (rawSpatial A g) 2 volume := by
  have hm : StronglyMeasurable (rawSpatial A g) := stronglyMeasurable_const.mul ((Lp.stronglyMeasurable g).comp_measurable A.toContinuousLinearEquiv.continuous.measurable)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  let W (x:Xspace d) := ‖g x‖^2
  have hw : Integrable W volume := (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hw' : Integrable W (Measure.map A volume) := by rw [spatial_map]; exact hw.smul_measure ENNReal.ofReal_ne_top
  have hWA := (integrable_map_measure hw'.aestronglyMeasurable A.toContinuousLinearEquiv.continuous.aemeasurable).mp hw'
  have H : Integrable (fun x:Xspace d=>‖(Real.sqrt (jacSpace A):ℂ)‖^2 * W (A x)) volume := hWA.const_mul _
  simpa only [rawSpatial,norm_mul,mul_pow,W] using H
def spatialVec {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (g:PhysicalH d) : PhysicalH d := (spatial_mem A g).toLp _
theorem spatialVec_ae {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (g:PhysicalH d) : spatialVec A g =ᵐ[volume] rawSpatial A g := (spatial_mem A g).coeFn_toLp
theorem spatial_gram {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (F G:PhysicalH d) :
    ⟪spatialVec A G,spatialVec A F⟫=⟪G,F⟫ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  let K (x:Xspace d) := F x*conj (G x)
  calc
    _ = ∫x:Xspace d,(jacSpace A:ℂ)*K (A x) := by
      apply integral_congr_ae; filter_upwards [spatialVec_ae A F,spatialVec_ae A G] with x h1 h2
      rw [h1,h2]; simp only [RCLike.inner_apply,rawSpatial,map_mul,Complex.conj_ofReal]
      have he : (Real.sqrt (jacSpace A):ℂ)^2=(jacSpace A:ℂ) := by exact_mod_cast Real.sq_sqrt (jacSpace_pos A).le
      rw [←he]; unfold K; ring
    _ = _ := by
      rw [integral_const_mul,spatial_integral A K,Algebra.smul_def]
      change (jacSpace A:ℂ)*(↑((jacSpace A)⁻¹)*∫x,K x)=_
      rw [Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (jacSpace_pos A).ne'),one_mul]; rfl
def spatialIso {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d where
  toFun := spatialVec A
  map_add' g h := by
    apply Lp.ext
    filter_upwards [spatialVec_ae A (g+h),spatialVec_ae A g,spatialVec_ae A h,
      (spatial_nonsingular A).ae (Lp.coeFn_add g h),Lp.coeFn_add (spatialVec A g) (spatialVec A h)] with x h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]; simp only [rawSpatial,h4,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [spatialVec_ae A (c•g),spatialVec_ae A g,(spatial_nonsingular A).ae (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (spatialVec A g)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]; rw [h1,h4,Pi.smul_apply,h2]; simp [rawSpatial,h3,mul_left_comm]
  norm_map' g := by
    have hh := congrArg Complex.re (spatial_gram A g g)
    change RCLike.re (inner ℂ (spatialVec A g) (spatialVec A g)) = RCLike.re (inner ℂ g g) at hh
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
    change ‖spatialVec A g‖=‖g‖
    nlinarith [norm_nonneg (spatialVec A g),norm_nonneg g]
theorem spatial_inverse {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (g:PhysicalH d) : spatialIso A (spatialIso A.symm g)=g := by
  apply Lp.ext
  filter_upwards [spatialVec_ae A (spatialIso A.symm g),(spatial_nonsingular A).ae (spatialVec_ae A.symm g)] with x hx hy
  change spatialVec A (spatialIso A.symm g) x=g x
  rw [hx]; change (Real.sqrt (jacSpace A):ℂ)*spatialVec A.symm g (A x)=_; rw [hy]
  have he : jacSpace A.symm=(jacSpace A)⁻¹ := by simp [jacSpace,LinearEquiv.det_coe_symm,abs_inv]
  simp only [rawSpatial,he,Real.sqrt_inv,Complex.ofReal_inv,A.symm_apply_apply,←mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jacSpace_pos A)).ne'),one_mul]
def spatialUnitary {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d :=
  LinearIsometryEquiv.ofSurjective (spatialIso A) (fun f=>⟨_,spatial_inverse A f⟩)
theorem wigner_spatial_hilbert {d:ℕ} (A:Xspace d≃ₗ[ℝ]Xspace d) (p v:Xspace d) (hdual:∀u,dotPh (A u) v=dotPh u p)
    (F G:PhysicalH d) (q:Xspace d) : wignerN (spatialUnitary A F) (spatialUnitary A G) q p=wignerN F G (A q) v := by
  change wignerN (spatialVec A F) (spatialVec A G) q p=_
  calc
    _=wignerN (rawSpatial A F) (rawSpatial A G) q p := by
      rw [wigner_hilbert _ _ (spatialVec A F) (spatialVec A G) EventuallyEq.rfl EventuallyEq.rfl,
        wigner_hilbert _ _ _ _ (spatialVec_ae A F) (spatialVec_ae A G)]
    _=_ := wigner_spatial_raw A p v hdual F G q
#print axioms wigner_spatial_hilbert
end
end Flandrin
