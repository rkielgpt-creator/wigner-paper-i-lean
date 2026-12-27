module
public import WignerOpposingTubeSpherePolynomialDot
public import WignerOpposingTubeZonalChordDot
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section


/-! Actual complex disk integral as its vertical chord integrals,
then the monotone substitution x=cos θ. This closes the geometric
leap between the sphere polynomial marginal and zonal convolution. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Metric Real Set intervalIntegral

def unitDiskXY : Set (ℝ×ℝ) := {p | p.1^2+p.2^2<1}

theorem unitDiskXY_measurable : MeasurableSet unitDiskXY := by
  unfold unitDiskXY
  exact measurableSet_lt (by fun_prop) measurable_const

theorem unitDiskXY_in_box :
    unitDiskXY⊆Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
  intro p hp
  change p.1^2+p.2^2<1 at hp
  exact ⟨⟨by nlinarith [sq_nonneg p.2],by nlinarith [sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1],by nlinarith [sq_nonneg p.1]⟩⟩

theorem complex_disk_equiv (z : ℂ) :
    z∈ball (0:ℂ) 1 ↔ Complex.measurableEquivRealProd z∈unitDiskXY := by
  simp only [Metric.mem_ball,dist_zero_right,Complex.measurableEquivRealProd_apply,unitDiskXY,mem_setOf_eq]
  rw [←sq_lt_sq₀ (norm_nonneg z) zero_le_one,Complex.sq_norm,Complex.normSq_apply] <;> ring_nf

theorem unitDiskXY_vertical (x : ℝ) :
    {y : ℝ | (x,y)∈unitDiskXY}=
      if x∈Ioo (-1:ℝ) 1 then Ioo (-Real.sqrt (1-x^2)) (Real.sqrt (1-x^2)) else ∅ := by
  by_cases hx : x∈Ioo (-1:ℝ) 1
  · rw [if_pos hx]
    have hx2 : 0<1-x^2 := by
      have := mul_pos (show 0<1-x by linarith [hx.2]) (show 0<1+x by linarith [hx.1])
      nlinarith
    have hS := Real.sq_sqrt hx2.le
    have hSp := Real.sqrt_pos.2 hx2
    ext y
    change x^2+y^2<1 ↔ -Real.sqrt (1-x^2)<y ∧ y<Real.sqrt (1-x^2)
    constructor
    · intro hy
      have hys : |y|<Real.sqrt (1-x^2) := by
        apply (sq_lt_sq₀ (abs_nonneg _) hSp.le).mp
        rw [sq_abs,hS]
        linarith
      exact abs_lt.mp hys
    · intro hy
      have hs := (sq_lt_sq₀ (abs_nonneg y) hSp.le).mpr (abs_lt.mpr hy)
      rw [sq_abs,hS] at hs
      linarith
  · rw [if_neg hx]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    change x^2+y^2<1 at hy
    exact hx ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg y]⟩

theorem complex_disk_integral_chords (F : ℝ×ℝ→ℝ) (hF : Continuous F) :
    (∫ z in ball (0:ℂ) 1,F (z.re,z.im))=
      ∫ θ in 0..π, sin θ*(∫ t in -sin θ..sin θ,F (cos θ,t)) := by
  let S := unitDiskXY
  let J := fun x : ℝ => ∫ t in -Real.sqrt (1-x^2)..Real.sqrt (1-x^2),F (x,t)
  have hS : MeasurableSet S := unitDiskXY_measurable
  have hi : Integrable (S.indicator F) (volume : Measure (ℝ×ℝ)) := by
    rw [integrable_indicator_iff hS]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      unitDiskXY_in_box
  have h1 : (∫ z in ball (0:ℂ) 1,F (z.re,z.im))=
      ∫ p : ℝ×ℝ,S.indicator F p := by
    rw [←MeasureTheory.integral_indicator measurableSet_ball]
    have hmp := Complex.volume_preserving_equiv_real_prod.integral_comp' (S.indicator F)
    rw [←hmp]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    change (ball (0:ℂ) 1).indicator (fun z : ℂ => F (z.re,z.im)) z=
      S.indicator F (Complex.measurableEquivRealProd z)
    by_cases hz:z∈ball (0:ℂ) 1
    · have hm : Complex.measurableEquivRealProd z∈S := (complex_disk_equiv z).mp hz
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem hm]
      rfl
    · have hn : Complex.measurableEquivRealProd z∉S := mt (complex_disk_equiv z).mpr hz
      rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hn]
  have h2 : (∫ p : ℝ×ℝ,S.indicator F p)=∫ x in Ioo (-1:ℝ) 1,J x := by
    rw [Measure.volume_eq_prod ℝ ℝ,MeasureTheory.integral_prod _ (by simpa [←Measure.volume_eq_prod ℝ ℝ] using hi),
      ←MeasureTheory.integral_indicator measurableSet_Ioo]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    have he : (fun y : ℝ => S.indicator F (x,y))=
      ({y : ℝ | (x,y)∈S}).indicator (fun y : ℝ => F (x,y)) := by
      funext y
      by_cases hy:(x,y)∈S <;> simp [hy]
    rw [he]
    change (∫ y, ({y : ℝ | (x,y)∈unitDiskXY}).indicator (fun y : ℝ => F (x,y)) y)=_
    rw [unitDiskXY_vertical]
    by_cases hx:x∈Ioo (-1:ℝ) 1
    · rw [if_pos hx,MeasureTheory.integral_indicator measurableSet_Ioo,
        indicator_of_mem hx]
      unfold J
      rw [intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (1-x^2)]),
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    · rw [if_neg hx,indicator_of_notMem hx]
      simp
  rw [h1,h2,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
  have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f:=Real.cos) (f':=fun θ => -sin θ) (g:=J) (a:=0) (b:=π)
    continuous_cos.continuousOn (fun θ _ => hasDerivAt_cos θ)
    (fun θ hθ => by
      simp only [min_eq_left pi_nonneg,max_eq_right pi_nonneg,mem_Ioo] at hθ
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le))
  rw [cos_zero,cos_pi,intervalIntegral.integral_symm (a:=-1) (b:=1)] at hc
  change (∫ θ in 0..π, J (cos θ)*(-sin θ))= -(∫ x in -1..1,J x) at hc
  simp_rw [mul_neg] at hc
  rw [intervalIntegral.integral_neg,neg_inj] at hc
  rw [←hc]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le pi_nonneg] at hθ
  unfold J
  change (∫ t in -Real.sqrt (1-(cos θ)^2)..Real.sqrt (1-(cos θ)^2),F (cos θ,t))*sin θ=
    sin θ*(∫ t in -sin θ..sin θ,F (cos θ,t))
  rw [←sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2]
  ring

theorem zonal_disk_integral_exact (m n : ℕ) (φ : ℝ) (hφ : φ∈Icc 0 π) :
    (1/π)*(∫ z in ball (0:ℂ) 1,
      zonalU m z.re*zonalU n (z.re*cos φ+z.im*sin φ)) =
      if m=n then zonalU n (cos φ)/(n+1:ℝ) else 0 := by
  let F : ℝ×ℝ→ℝ := fun p => zonalU m p.1*zonalU n (p.1*cos φ+p.2*sin φ)
  have hF : Continuous F :=
    (zonalU_continuous m).comp continuous_fst |>.mul ((zonalU_continuous n).comp (by fun_prop))
  have h := complex_disk_integral_chords F hF
  change (∫ z in ball (0:ℂ) 1,zonalU m z.re*zonalU n (z.re*cos φ+z.im*sin φ))=_ at h
  rw [h]
  have he (θ : ℝ) :
      sin θ*(∫ t in -sin θ..sin θ,F (cos θ,t))=
      zonalU m (cos θ)*sin θ*
        (∫ t in -sin θ..sin θ,zonalU n (cos θ*cos φ+t*sin φ)) := by
    unfold F
    change sin θ*(∫ t in -sin θ..sin θ,zonalU m (cos θ)*zonalU n (cos θ*cos φ+t*sin φ))=_
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [he]
  exact zonalDiskConvolution_exact m n φ hφ

#print axioms complex_disk_integral_chords
#print axioms zonal_disk_integral_exact

end Wigner.Opposing.Tube
