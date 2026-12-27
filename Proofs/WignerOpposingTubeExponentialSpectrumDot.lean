module
public import WignerOpposingTubeZonalCoefficientDot

@[expose] public section

/-! Actual exponential angular operator spectrum and exact least
uniform norm bound. Finite polynomial diagonals converge in operator
norm. No assumed harmonic completeness, multiplicity factor, or
unproved Fourier-Bessel operator identity enters this argument. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Filter MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace Topology

theorem angularFiniteDiagonal_projection (s:Finset ℕ) (a:ℕ→ℂ)
    (n:ℕ) (f:TubeAngularL2) :
    angularFiniteDiagonal s a (angularZonalProj n f)=
      if n∈s then a n • angularZonalProj n f else 0 := by
  classical
  rw [angularFiniteDiagonal_apply]
  have h (m:ℕ):angularZonalProj m (angularZonalProj n f)=
      if m=n then angularZonalProj n f else 0 := by
    have hh:=congrArg (fun A:TubeAngularL2→L[ℂ]TubeAngularL2=>A f)
      (angularZonalProj_comp m n)
    by_cases he:m=n
    · simpa [he] using hh
    · simpa [he] using hh
  simp_rw [h,smul_ite,smul_zero]
  by_cases hn:n∈s
  · rw [if_pos hn,Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro m hm hne
      simp [hne]
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m hm
    have hne:m≠n:=fun e=>hn (e ▸ hm)
    simp [hne]

theorem angularPolynomialKernel_projection (p:ℂ[X]) (n:ℕ) (f:TubeAngularL2) :
    angularKernelOperatorCLM (angularPolynomialKernel p) (angularZonalProj n f)=
      angularPolynomialCoordinates p n • angularZonalProj n f := by
  classical
  rw [angularPolynomialKernel_operator,angularFiniteDiagonal_projection]
  by_cases h:n∈(angularPolynomialCoordinates p).support
  · simp [h]
  · simp [h,Finsupp.notMem_support_iff.mp h]

def angularExponentialOperator (w:ℂ) : TubeAngularL2→L[ℂ]TubeAngularL2 :=
  angularKernelOperatorCLM (angularExponentialKernel w)

def angularExponentialEigenvalue (n:ℕ) (w:ℂ) : ℂ :=
  angularHalfCoefficientCLM n (angularExponentialKernel w)

theorem angularExponentialOperator_projection (n:ℕ) (w:ℂ) (f:TubeAngularL2) :
    angularExponentialOperator w (angularZonalProj n f)=
      angularExponentialEigenvalue n w • angularZonalProj n f := by
  let v:=angularZonalProj n f
  let Ap:=fun N=>angularKernelOperatorCLM
    (angularPolynomialKernel (angularExponentialTaylor w N))
  have hK:=angularExponentialTaylor_tendsto w
  have hA:Tendsto Ap atTop (𝓝 (angularExponentialOperator w)) :=
    (angularKernelOperatorCLM.continuous.tendsto _).comp hK
  have hAv:Tendsto (fun N=>Ap N v) atTop (𝓝 (angularExponentialOperator w v)) :=
    ((ContinuousLinearMap.apply ℂ TubeAngularL2 v).continuous.tendsto _).comp hA
  have hC:Tendsto (fun N=>angularHalfCoefficientCLM n
      (angularPolynomialKernel (angularExponentialTaylor w N)))
      atTop (𝓝 (angularExponentialEigenvalue n w)) :=
    ((angularHalfCoefficientCLM n).continuous.tendsto _).comp hK
  have hCv:Tendsto (fun N=>angularHalfCoefficientCLM n
      (angularPolynomialKernel (angularExponentialTaylor w N)) • v)
      atTop (𝓝 (angularExponentialEigenvalue n w • v)) :=
    hC.smul tendsto_const_nhds
  have he (N:ℕ):Ap N v=angularHalfCoefficientCLM n
      (angularPolynomialKernel (angularExponentialTaylor w N)) • v := by
    unfold Ap v
    rw [angularPolynomialKernel_projection,angularHalfCoefficient_polynomial]
  simp_rw [←he] at hCv
  exact tendsto_nhds_unique hAv hCv

theorem angularExponentialOperator_on_column (n:ℕ) (w:ℂ) (x:TubeSphere) :
    angularExponentialOperator w (angularZonalColumn n x)=
      angularExponentialEigenvalue n w • angularZonalColumn n x := by
  have h:=angularExponentialOperator_projection n w (angularZonalColumn n x)
  simpa only [angularZonalColumn_fixed] using h

theorem angularExponentialEigenvalue_lower (n:ℕ) (w:ℂ) :
    ‖angularExponentialEigenvalue n w‖≤‖angularExponentialOperator w‖ := by
  let v:=angularZonalColumn n tubePole
  have hv:0<‖v‖:=norm_pos_iff.mpr (angularZonalColumn_nonzero n tubePole)
  have h:‖angularExponentialOperator w v‖≤‖angularExponentialOperator w‖*‖v‖ :=
    (angularExponentialOperator w).le_opNorm v
  rw [angularExponentialOperator_on_column,norm_smul] at h
  exact le_of_mul_le_mul_right h hv

theorem angularPolynomialEigenvalue_difference (p:ℂ[X]) (n:ℕ) (w:ℂ) :
    ‖angularPolynomialCoordinates p n-angularExponentialEigenvalue n w‖≤
      ‖angularKernelOperatorCLM (angularPolynomialKernel p)-angularExponentialOperator w‖ := by
  let v:=angularZonalColumn n tubePole
  have hv:0<‖v‖:=norm_pos_iff.mpr (angularZonalColumn_nonzero n tubePole)
  have hp:angularKernelOperatorCLM (angularPolynomialKernel p) v=
      angularPolynomialCoordinates p n • v := by
    have h:=angularPolynomialKernel_projection p n v
    simpa only [v,angularZonalColumn_fixed] using h
  have he:angularExponentialOperator w v=angularExponentialEigenvalue n w • v :=
    angularExponentialOperator_on_column n w tubePole
  have h:‖(angularKernelOperatorCLM (angularPolynomialKernel p)-angularExponentialOperator w) v‖≤
      ‖angularKernelOperatorCLM (angularPolynomialKernel p)-angularExponentialOperator w‖*‖v‖ :=
    (angularKernelOperatorCLM (angularPolynomialKernel p)-angularExponentialOperator w).le_opNorm v
  change ‖angularKernelOperatorCLM (angularPolynomialKernel p) v-angularExponentialOperator w v‖≤_ at h
  rw [hp,he,←sub_smul,norm_smul] at h
  exact le_of_mul_le_mul_right h hv

theorem angularExponentialOperator_norm_upper (w:ℂ) {M:ℝ}
    (hM:0≤M) (h:∀ n,‖angularExponentialEigenvalue n w‖≤M) :
    ‖angularExponentialOperator w‖≤M := by
  let A:=angularExponentialOperator w
  let Ap:=fun N=>angularKernelOperatorCLM
    (angularPolynomialKernel (angularExponentialTaylor w N))
  have ht:Tendsto Ap atTop (𝓝 A) :=
    (angularKernelOperatorCLM.continuous.tendsto _).comp (angularExponentialTaylor_tendsto w)
  have hb (N:ℕ):‖Ap N‖≤M+‖Ap N-A‖ := by
    let p:=angularExponentialTaylor w N
    change ‖angularKernelOperatorCLM (angularPolynomialKernel p)‖≤
      M+‖angularKernelOperatorCLM (angularPolynomialKernel p)-A‖
    rw [angularPolynomialKernel_operator p]
    apply angularFiniteDiagonal_norm_upper _ _
      (add_nonneg hM (norm_nonneg _))
    intro n hn
    calc
      _≤‖angularExponentialEigenvalue n w‖+
          ‖angularPolynomialCoordinates p n-angularExponentialEigenvalue n w‖ :=
        norm_le_norm_add_norm_sub' _ _
      _≤M+‖angularFiniteDiagonal (angularPolynomialCoordinates p).support
          (angularPolynomialCoordinates p)-A‖ := by
        have hd:=angularPolynomialEigenvalue_difference p n w
        rw [angularPolynomialKernel_operator] at hd
        exact add_le_add (h n) hd
  have hright:Tendsto (fun N=>M+‖Ap N-A‖) atTop (𝓝 M) := by
    have hz:Tendsto (fun N=>‖Ap N-A‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using
        (ht.sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>A) atTop (𝓝 A))).norm
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _:ℕ=>M) atTop (𝓝 M)).add hz
  exact le_of_tendsto_of_tendsto' ht.norm hright hb

theorem angularExponentialOperator_norm_iff (w:ℂ) {M:ℝ} (hM:0≤M) :
    ‖angularExponentialOperator w‖≤M ↔
      ∀ n,‖angularExponentialEigenvalue n w‖≤M := by
  constructor
  · intro h n
    exact (angularExponentialEigenvalue_lower n w).trans h
  · exact angularExponentialOperator_norm_upper w hM

/-- The literal manuscript area-normalized angular factor, with
Bessel index n+1 and no angular multiplicity. -/
theorem angularExponentialOperator_area_norm_iff {w:ℂ} (hw:w≠0)
    {M:ℝ} (hM:0≤M) :
    ‖(2*(Real.pi:ℂ)^2) • angularExponentialOperator w‖≤M ↔
      ∀ n,‖(2*(Real.pi:ℂ))^2*angularBessel (n+1) w/w‖≤M := by
  let C:ℂ:=2*(Real.pi:ℂ)^2
  have hC:0<‖C‖ := by
    apply norm_pos_iff.mpr
    unfold C
    have hp:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp)
  have hformula (n:ℕ):C*angularExponentialEigenvalue n w=
      (2*(Real.pi:ℂ))^2*angularBessel (n+1) w/w := by
    unfold C angularExponentialEigenvalue
    rw [angularHalfCoefficient_exponential]
    exact angular_exp_eigenvalue_formula n hw
  change ‖C • angularExponentialOperator w‖≤M ↔ _
  simp_rw [←hformula,norm_mul,norm_smul,mul_comm ‖C‖,←le_div_iff₀ hC]
  exact angularExponentialOperator_norm_iff w (div_nonneg hM hC.le)

theorem angularExponentialOperator_zero :
    angularExponentialOperator 0=angularZonalProj 0 := by
  unfold angularExponentialOperator
  have h:angularExponentialKernel 0=angularZonalKernel 0 := by
    ext xy
    change Complex.exp (0*angularDotKernel xy)=
      (zonalProjectionKernel 0 xy.1 xy.2:ℂ)
    simp [zonalProjectionKernel,zonalU]
  rw [h,angularKernelOperatorCLM_apply]
  rfl

#print axioms angularExponentialOperator_projection
#print axioms angularPolynomialEigenvalue_difference
#print axioms angularExponentialOperator_norm_iff
#print axioms angularExponentialOperator_area_norm_iff
#print axioms angularExponentialOperator_zero
end Wigner.Opposing.Tube
