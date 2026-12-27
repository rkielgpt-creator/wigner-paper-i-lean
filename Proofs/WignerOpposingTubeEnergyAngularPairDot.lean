module
public import WignerOpposingTubeEnergyShellDot
public import WignerOpposingTubeIntegratedAngularRadialDot

@[expose] public section

/-! Exact physical angular pairings on the continuous test core, before
any norm estimate. The same signed complex kernel is integrated; there
is no pointwise absolute value or angular multiplicity. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped BigOperators ComplexInnerProductSpace ComplexConjugate

theorem angular_exponential_continuous_pair (w:ℂ) (f g:C(TubeSphere,ℂ)):
    inner ℂ (ContinuousMap.toLp 2 tubeSphereProb ℂ g)
      (angularExponentialOperator w (ContinuousMap.toLp 2 tubeSphereProb ℂ f)) =
      ∫ ω:TubeSphere,∫ ψ:TubeSphere,
        (f ψ*angularExponentialKernel w (ψ,ω))*conj (g ω)
        ∂tubeSphereProb ∂tubeSphereProb := by
  unfold angularExponentialOperator
  rw [angularKernelOperatorCLM_apply,angularKernelOp_apply,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with ω
  rw [kernelToC_apply]
  have he:(∫ ψ,(ContinuousMap.toLp 2 tubeSphereProb ℂ f) ψ *
      angularExponentialKernel w (ψ,ω) ∂tubeSphereProb)=
      ∫ ψ,f ψ*angularExponentialKernel w (ψ,ω) ∂tubeSphereProb:=by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) tubeSphereProb f] with ψ hψ
    rw [hψ]
  rw [he,integral_mul_const]

theorem angular_dot_symm (ω ψ:TubeSphere):
    angularDotKernel (ψ,ω)=angularDotKernel (ω,ψ):=by
  change (inner ℝ (ψ:TubeE4) (ω:TubeE4):ℂ)=(inner ℝ (ω:TubeE4) (ψ:TubeE4):ℂ)
  rw [real_inner_comm]

/-- The actual normalized sphere pairing of two physical energy
slices, with phases intact and exact π factors on both sides. -/
theorem energy_angular_exponential_pair {a b c d:ℝ}
    (f g:TubeE4→ℂ) (hf:Continuous f) (hg:Continuous g)
    (v:TubeEnergyInterval a b) (u:TubeEnergyInterval c d) (w:ℂ):
    inner ℂ (tubeEnergyAngularWave g hg u)
      (angularExponentialOperator w (tubeEnergyAngularWave f hf v))=
      ∫ ω:TubeSphere,∫ ψ:TubeSphere,
        (((Real.pi*Real.sqrt (v:ℝ):ℝ):ℂ)*f (Real.sqrt (v:ℝ) • (ψ:TubeE4))) *
        Complex.exp (w*angularDotKernel (ω,ψ)) *
        conj (((Real.pi*Real.sqrt (u:ℝ):ℝ):ℂ)*
          g (Real.sqrt (u:ℝ) • (ω:TubeE4))) ∂tubeSphereProb ∂tubeSphereProb := by
  change inner ℂ (ContinuousMap.toLp 2 tubeSphereProb ℂ ((tubeEnergyWaveCM g hg).curry u))
    (angularExponentialOperator w (ContinuousMap.toLp 2 tubeSphereProb ℂ ((tubeEnergyWaveCM f hf).curry v)))=_
  rw [angular_exponential_continuous_pair]
  apply integral_congr_ae
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with ψ
  simp only [tubeEnergyWaveCM,ContinuousMap.curry_apply,ContinuousMap.coe_mk]
  simp only [angularExponentialKernel,ContinuousMap.coe_mk]
  rw [angular_dot_symm ω ψ]

#print axioms angular_exponential_continuous_pair
#print axioms angular_dot_symm
#print axioms energy_angular_exponential_pair
end Wigner.Opposing.Tube
