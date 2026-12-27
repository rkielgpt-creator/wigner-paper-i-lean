module
public import WignerOpposingTubeAngularPeakDot

@[expose] public section

/-! The strong resolution of identity and actual Bessel spectral
expansion. Density follows from the explicit probability peak
operator, while the orthogonal partial sums remain contractions. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Filter MeasureTheory Polynomial
open scoped BigOperators InnerProductSpace Topology ENNReal

def angularPartialResolution (N:ℕ) : TubeAngularL2→L[ℂ]TubeAngularL2 :=
  angularFiniteDiagonal (Finset.range N) (fun _=>1)

theorem angularPartialResolution_norm (N:ℕ) : ‖angularPartialResolution N‖≤1 := by
  unfold angularPartialResolution
  apply angularFiniteDiagonal_norm_upper _ _ zero_le_one
  simp

theorem angularPartialResolution_sum (N:ℕ) (f:TubeAngularL2) :
    angularPartialResolution N f=∑ n∈Finset.range N,angularZonalProj n f := by
  unfold angularPartialResolution
  rw [angularFiniteDiagonal_apply]
  simp

theorem angularPartialResolution_projection (N n:ℕ) (h:n<N) (f:TubeAngularL2) :
    angularPartialResolution N (angularZonalProj n f)=angularZonalProj n f := by
  unfold angularPartialResolution
  rw [angularFiniteDiagonal_projection,if_pos (Finset.mem_range.mpr h),one_smul]

theorem angularPartialResolution_polynomial (N:ℕ) (p:ℂ[X])
    (h:∀ n∈(angularPolynomialCoordinates p).support,n<N) (f:TubeAngularL2) :
    angularPartialResolution N (angularKernelOperatorCLM (angularPolynomialKernel p) f)=
      angularKernelOperatorCLM (angularPolynomialKernel p) f := by
  rw [angularPolynomialKernel_operator]
  simp_rw [angularFiniteDiagonal_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [angularPartialResolution_projection N n (h n hn)]

set_option maxHeartbeats 800000 in
theorem angularPolynomialOperator_dense_outputs (f:TubeAngularL2) {ε:ℝ} (hε:0<ε) :
    ∃ (p:ℂ[X]) (g:C(TubeSphere,ℂ)),
      ‖f-angularKernelOperatorCLM (angularPolynomialKernel p)
        (ContinuousMap.toLp 2 tubeSphereProb ℂ g)‖<ε := by
  have hd: DenseRange (ContinuousMap.toLp 2 tubeSphereProb ℂ :
      C(TubeSphere,ℂ)→L[ℂ]TubeAngularL2) :=
    ContinuousMap.toLp_denseRange (p:=2) ℂ tubeSphereProb ℂ (by norm_num)
  obtain ⟨g,hg⟩:=Metric.denseRange_iff.mp hd f (ε/2) (by positivity)
  let v:=ContinuousMap.toLp 2 tubeSphereProb ℂ g
  have hv:‖f-v‖<ε/2 := by simpa only [v,dist_eq_norm] using hg
  have ht:=angularPeakOperator_strong_continuous g
  obtain ⟨n,hn⟩:=((Metric.tendsto_nhds.1 ht) (ε/2) (by positivity)).exists
  let p:=angularPeakPolynomial n
  let q:=angularKernelOperatorCLM (angularPolynomialKernel p) v
  have hq:‖v-q‖<ε/2 := by
    rw [dist_eq_norm] at hn
    change ‖q-v‖<ε/2 at hn
    rw [norm_sub_rev v q]
    exact hn
  refine ⟨p,g,?_⟩
  change ‖f-q‖<ε
  calc
    ‖f-q‖=‖(f-v)+(v-q)‖:=by congr 1; abel
    _≤‖f-v‖+‖v-q‖:=norm_add_le _ _
    _<ε:=by linarith

/-- Strong identity resolution on the full actual S³ L² space. -/
theorem angularPartialResolution_strong (f:TubeAngularL2) :
    Tendsto (fun N=>angularPartialResolution N f) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨p,g,hpg⟩:=angularPolynomialOperator_dense_outputs f (by positivity : 0<ε/2)
  let q:=angularKernelOperatorCLM (angularPolynomialKernel p)
    (ContinuousMap.toLp 2 tubeSphereProb ℂ g)
  have hq:‖f-q‖<ε/2:=hpg
  let bound:ℕ:=((angularPolynomialCoordinates p).support.sup id)+1
  filter_upwards [eventually_ge_atTop bound] with N hN
  have hin (n:ℕ) (hn:n∈(angularPolynomialCoordinates p).support):n<N := by
    have hle:n≤(angularPolynomialCoordinates p).support.sup id:=Finset.le_sup (f:=id) hn
    exact (Nat.lt_succ_of_le hle).trans_le hN
  have hfix:angularPartialResolution N q=q:=
    angularPartialResolution_polynomial N p hin _
  have hnorm:‖angularPartialResolution N (f-q)‖≤‖f-q‖ := by
    calc
      _≤‖angularPartialResolution N‖*‖f-q‖:=(angularPartialResolution N).le_opNorm _
      _≤1*‖f-q‖:=mul_le_mul_of_nonneg_right (angularPartialResolution_norm N) (norm_nonneg _)
      _=_:=one_mul _
  rw [dist_eq_norm]
  calc
    ‖angularPartialResolution N f-f‖=
        ‖angularPartialResolution N (f-q)+(q-f)‖:=by
      rw [map_sub,hfix]
      congr 1
      abel
    _≤‖angularPartialResolution N (f-q)‖+‖q-f‖:=norm_add_le _ _
    _≤‖f-q‖+‖f-q‖:=by rw [norm_sub_rev q f]; exact add_le_add hnorm le_rfl
    _<ε:=by linarith

theorem angularProjectedNorm_sq_tendsto (f:TubeAngularL2) :
    Tendsto (fun N=>∑ n∈Finset.range N,‖angularZonalProj n f‖^2)
      atTop (𝓝 (‖f‖^2)) := by
  have h:∀ N:ℕ,‖angularPartialResolution N f‖^2=
      ∑ n∈Finset.range N,‖angularZonalProj n f‖^2 := by
    intro N
    rw [angularPartialResolution_sum,angularZonalProj_sum_sq]
  simpa only [h] using ((angularPartialResolution_strong f).norm.pow 2)

/-- Literal strong Bessel diagonalization, every degree once. -/
theorem angularExponentialOperator_spectral_tendsto (w:ℂ) (f:TubeAngularL2) :
    Tendsto (fun N=>∑ n∈Finset.range N,angularExponentialEigenvalue n w • angularZonalProj n f)
      atTop (𝓝 (angularExponentialOperator w f)) := by
  have h:∀ N:ℕ,angularExponentialOperator w (angularPartialResolution N f)=
      ∑ n∈Finset.range N,angularExponentialEigenvalue n w • angularZonalProj n f := by
    intro N
    rw [angularPartialResolution_sum,map_sum]
    simp_rw [angularExponentialOperator_projection]
  simpa only [Function.comp_def,h] using
    ((angularExponentialOperator w).continuous.tendsto f).comp (angularPartialResolution_strong f)

#print axioms angularPolynomialOperator_dense_outputs
#print axioms angularPartialResolution_strong
#print axioms angularProjectedNorm_sq_tendsto
#print axioms angularExponentialOperator_spectral_tendsto
end Wigner.Opposing.Tube
