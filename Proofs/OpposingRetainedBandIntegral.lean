module
public import OpposingRetainedIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingTemporal.Stationary.Low Wigner.PaperOneTrapasso
open scoped InnerProductSpace SchwartzMap

theorem retained_tensor_test_ae (g : TubeAngularL2) (f : 𝓢(ℝ,ℂ)) :
    ∀ᵐ x, retainedPhysicalTensor g (f.toLp 2 volume) x = sphericalLift g f (tubeCartesian x) := by
  have he := sphericalLift_congr g (Lp.stronglyMeasurable (f.toLp 2 volume)).measurable
    f.continuous.measurable (Lp.memLp _) (f.memLp 2 two_ne_zero volume)
    (f.coeFn_toLp two_ne_zero volume)
  filter_upwards [retained_physical_tensor_ae g (f.toLp 2 volume),
    tubeCartesian_measurePreserving.quasiMeasurePreserving.ae he] with x hx hy
  exact hx.trans hy

theorem retained_test_kernel (e τ t : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)) :
    ⟪retainedPhysicalTensor h (v.toLp 2 volume),
      globalShearFamily 4 e (inv_pos.mpr (zero_lt_one.trans_le hR)) (τ,t)
        (retainedPhysicalTensor g (f.toLp 2 volume))⟫_ℂ =
    ∫ x, ∫ y, retainedWeylEntry (shearB e) (frequency (1/R) τ) t (fun _ => 1) h g v f (x,y) := by
  rw [globalShearFamily,dampedShear_exact,ShearVacuum.weyl_kernel,one_div]
  apply integral_congr_ae
  filter_upwards [retained_tensor_test_ae h v] with x hx
  apply integral_congr_ae
  filter_upwards [retained_tensor_test_ae g f] with y hy
  rw [hx,hy,retainedWeylEntry,one_mul]
  rfl

theorem retained_integral_pair {A : ℝ × ℝ → PhysOp 4} {m : ℝ × ℝ → ℝ}
    (hi : Integrable (retainedMasked A m) volume) (v f : PhysicalH 4) :
    ⟪v,retainedIntegral A m f⟫_ℂ =
      ∫ τ in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), ⟪v,retainedMasked A m (τ,t) f⟫_ℂ := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hm : (volume : Measure (ℝ × ℝ)).restrict retainedQuadrant = μ.prod μ := by
    unfold μ
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hi' : Integrable (retainedMasked A m) (μ.prod μ) := by rw [← hm]; exact hi.integrableOn
  have heval := (ContinuousLinearMap.apply ℂ (PhysicalH 4) f).integrable_comp hi'
  have hpair := (innerSL ℂ v).integrable_comp heval
  rw [retainedIntegral,hm,ContinuousLinearMap.integral_apply hi' f]
  exact ((innerSL ℂ v).integral_comp_comm heval).symm.trans (integral_prod _ hpair)

theorem retained_band_integrable {e L R q : ℝ} {χz : ℝ → ℝ} (k : ℕ)
    {A : ℝ × ℝ → PhysOp 4} (hA : Integrable A volume)
    (hz : Continuous χz) (hb : ∀ x, χz x ∈ Icc (0:ℝ) 1) :
    Integrable (retainedMasked A (retainedBandMask e L R χz q k)) volume := by
  apply retained_integrable_mask hA
  · have hc := retained_cut_smooth.continuous.measurable
    have hs := retained_shell_smooth.continuous.measurable
    have hm := hz.measurable
    unfold retainedBandMask retainedTime retainedCore center gamma
    fun_prop
  intro p
  have mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      x*y ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have sub (x : ℝ) : 1-retainedCut x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (retained_cut_range _).2,sub_le_self _ (retained_cut_range _).1⟩
  exact mul (mul (mul (hb _) (retained_shell_range _)) (sub _)) (sub _)

#print axioms retained_tensor_test_ae
#print axioms retained_test_kernel
#print axioms retained_integral_pair
#print axioms retained_band_integrable
end Wigner.Opposing.Tube
