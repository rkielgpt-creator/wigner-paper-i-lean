module
public import WignerOpposingTubeZonalPolynomialSpanDot
public import WignerOpposingTubeAngularBesselDot

@[expose] public section

/-! The exact angular coefficient as a continuous linear functional
on the actual kernel. Orthogonality gives the polynomial coordinate
exactly, and the exponential specialization is the manuscript Bessel
coefficient, including its area normalization. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Filter MeasureTheory Real Metric Set intervalIntegral Polynomial
open scoped BigOperators InnerProductSpace Topology Interval

def tubePole : TubeSphere :=
  ⟨tubeE0,mem_sphere_zero_iff_norm.mpr tubeE0_norm⟩

theorem tubeAngle_norm (θ:ℝ) : ‖cos θ • tubeE0+sin θ • tubeE1‖=1 := by
  have h : ‖cos θ • tubeE0+sin θ • tubeE1‖^2=cos θ^2+sin θ^2 := by
    rw [←real_inner_self_eq_norm_sq]
    have h10 : ⟪tubeE1,tubeE0⟫_ℝ=0 := by rw [real_inner_comm tubeE0 tubeE1,tubeE01_inner]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,tubeE0_norm,tubeE1_norm,tubeE01_inner,h10]
    simp only [mul_one,mul_zero,add_zero,zero_add,sq_abs] <;> ring
  rw [cos_sq_add_sin_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (by norm_num))

def tubeAngle (θ:ℝ) : TubeSphere :=
  ⟨cos θ • tubeE0+sin θ • tubeE1,mem_sphere_zero_iff_norm.mpr (tubeAngle_norm θ)⟩

theorem tubeAngle_continuous : Continuous tubeAngle := by
  unfold tubeAngle
  exact Continuous.subtype_mk (by fun_prop) _

theorem tubePole_angle_inner (θ:ℝ) :
    ⟪(tubePole:TubeE4),(tubeAngle θ:TubeE4)⟫_ℝ=cos θ := by
  change ⟪tubeE0,cos θ • tubeE0+sin θ • tubeE1⟫_ℝ=cos θ
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,tubeE0_norm,tubeE01_inner]
  ring

def angularHalfWeight (n:ℕ) (θ:ℝ) : ℂ :=
  (zonalU n (cos θ):ℂ)*(sin θ:ℂ)^2

theorem angularHalfWeight_continuous (n:ℕ) :
    Continuous (angularHalfWeight n) := by
  unfold angularHalfWeight
  exact (Complex.continuous_ofReal.comp ((zonalU_continuous n).comp continuous_cos)).mul
    ((Complex.continuous_ofReal.comp continuous_sin).pow _)

def angularHalfIntegrand (n:ℕ) (K:Kernel TubeSphere) (θ:ℝ) : ℂ :=
  K (tubePole,tubeAngle θ)*angularHalfWeight n θ

theorem angularHalfIntegrand_continuous (n:ℕ) (K:Kernel TubeSphere) :
    Continuous (angularHalfIntegrand n K) :=
  (K.continuous.comp (continuous_const.prodMk tubeAngle_continuous)).mul
    (angularHalfWeight_continuous n)

def angularHalfCoefficient (n:ℕ) (K:Kernel TubeSphere) : ℂ :=
  (2/(Real.pi*(n+1):ℂ))*(∫ θ in 0..Real.pi,angularHalfIntegrand n K θ)

theorem angularHalfCoefficient_bound (n:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ K:Kernel TubeSphere,‖angularHalfCoefficient n K‖≤C*‖K‖ := by
  have hc : IsCompact (Icc (0:ℝ) Real.pi) := isCompact_Icc
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuousOn
    (angularHalfWeight_continuous n).continuousOn
  refine ⟨‖(2/(Real.pi*(n+1):ℂ))‖*|M| *Real.pi,by positivity,?_⟩
  intro K
  have hi:‖∫ θ in 0..Real.pi,angularHalfIntegrand n K θ‖≤(‖K‖*|M|)*|Real.pi-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    have hθ' : θ∈Icc 0 Real.pi := by
      rw [Set.uIoc_of_le pi_pos.le] at hθ
      exact ⟨hθ.1.le,hθ.2⟩
    unfold angularHalfIntegrand
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm K _) ((hM θ hθ').trans (le_abs_self _))
      (norm_nonneg _) (norm_nonneg _)
  unfold angularHalfCoefficient
  rw [norm_mul]
  calc
    _≤‖(2/(Real.pi*(n+1):ℂ))‖*((‖K‖*|M|)*|Real.pi-0|) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _=‖(2/(Real.pi*(n+1):ℂ))‖*|M| *Real.pi*‖K‖ := by rw [sub_zero,abs_of_pos pi_pos]; ring

def angularHalfCoefficientLinear (n:ℕ) : Kernel TubeSphere→ₗ[ℂ]ℂ where
  toFun:=angularHalfCoefficient n
  map_add' K L := by
    unfold angularHalfCoefficient
    rw [←mul_add,←intervalIntegral.integral_add
      ((angularHalfIntegrand_continuous n K).intervalIntegrable _ _)
      ((angularHalfIntegrand_continuous n L).intervalIntegrable _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    unfold angularHalfIntegrand
    change (K (tubePole,tubeAngle θ)+L (tubePole,tubeAngle θ))*angularHalfWeight n θ=_
    ring
  map_smul' a K := by
    unfold angularHalfCoefficient
    change (2/(Real.pi*(n+1):ℂ))*(∫ θ in 0..Real.pi,angularHalfIntegrand n (a • K) θ)=
      a*((2/(Real.pi*(n+1):ℂ))*(∫ θ in 0..Real.pi,angularHalfIntegrand n K θ))
    have h (θ:ℝ):angularHalfIntegrand n (a • K) θ=a*angularHalfIntegrand n K θ := by
      unfold angularHalfIntegrand
      change (a*K (tubePole,tubeAngle θ))*angularHalfWeight n θ=_
      ring
    simp_rw [h,intervalIntegral.integral_const_mul]
    ring

def angularHalfCoefficientCLM (n:ℕ) : Kernel TubeSphere→L[ℂ]ℂ :=
  (angularHalfCoefficientLinear n).mkContinuous (Classical.choose (angularHalfCoefficient_bound n))
    (Classical.choose_spec (angularHalfCoefficient_bound n)).2

theorem angularHalfCoefficientCLM_apply (n:ℕ) (K:Kernel TubeSphere) :
    angularHalfCoefficientCLM n K=angularHalfCoefficient n K := rfl

theorem angularHalfCoefficient_zonal (n m:ℕ) :
    angularHalfCoefficientCLM n (angularZonalKernel m)=if n=m then 1 else 0 := by
  rw [angularHalfCoefficientCLM_apply]
  unfold angularHalfCoefficient
  have he (θ:ℝ):
      angularHalfIntegrand n (angularZonalKernel m) θ=
        (m+1:ℂ)*((zonalU m (cos θ)*zonalU n (cos θ)*(sin θ)^2:ℝ):ℂ) := by
    unfold angularHalfIntegrand angularHalfWeight
    change (zonalProjectionKernel m tubePole (tubeAngle θ):ℂ)*_=_
    unfold zonalProjectionKernel
    rw [tubePole_angle_inner]
    push_cast
    ring
  simp_rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    zonalU_orthogonality]
  by_cases h:n=m
  · subst m
    simp only [if_pos rfl]
    push_cast
    have hn:(n+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hp:(Real.pi:ℂ)≠0 := by exact_mod_cast pi_ne_zero
    field_simp [hn,hp] <;> ring
  · simp [h,Ne.symm h]

theorem angularHalfCoefficient_polynomial (n:ℕ) (p:ℂ[X]) :
    angularHalfCoefficientCLM n (angularPolynomialKernel p)=
      angularPolynomialCoordinates p n := by
  rw [angularPolynomialKernel_expansion,map_sum]
  simp only [map_smul,angularHalfCoefficient_zonal,smul_eq_mul,mul_ite,mul_one,mul_zero]
  classical
  by_cases hn:n∈(angularPolynomialCoordinates p).support
  · rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro m hm hne
      simp [hne.symm]
  · have hz:angularPolynomialCoordinates p n=0:=Finsupp.notMem_support_iff.mp hn
    rw [hz]
    apply Finset.sum_eq_zero
    intro m hm
    have hne:n≠m := fun h=>hn (h.symm ▸ hm)
    simp [hne]

theorem angularHalfCoefficient_exponential (n:ℕ) (w:ℂ) :
    angularHalfCoefficientCLM n (angularExponentialKernel w)=angularExpCoeff n w/(n+1:ℂ) := by
  rw [angularHalfCoefficientCLM_apply]
  unfold angularHalfCoefficient angularExpCoeff
  have h (θ:ℝ):
      angularHalfIntegrand n (angularExponentialKernel w) θ=
        Complex.exp (w*(cos θ:ℂ))*(zonalU n (cos θ):ℂ)*(sin θ:ℂ)^2 := by
    unfold angularHalfIntegrand angularHalfWeight
    change Complex.exp (w*(⟪(tubePole:TubeE4),(tubeAngle θ:TubeE4)⟫_ℝ:ℂ))*_=_
    rw [tubePole_angle_inner]
    ring
  simp_rw [h]
  have hn:(n+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp:(Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hn,hp] <;> ring

#print axioms angularHalfCoefficient_bound
#print axioms angularHalfCoefficient_zonal
#print axioms angularHalfCoefficient_polynomial
#print axioms angularHalfCoefficient_exponential
end Wigner.Opposing.Tube
