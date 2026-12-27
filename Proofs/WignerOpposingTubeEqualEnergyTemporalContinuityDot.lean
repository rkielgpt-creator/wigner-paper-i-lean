module
public import WignerOpposingTubeEqualEnergyAngularContinuityDot
@[expose] public section

/-! Actual support and input continuity of the physical temporal
kernels. The temporal coefficients are controlled on the positive
collar by the author TimeData; for the integrability argument only,
they may be continuously clamped to the closed z interval. This
clamping changes none of the physical integrals. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

theorem tubeNonstatBase_zero_output
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (σ q η g:ℝ)
    {a b c d t:ℝ} (hES:tsupport E⊆Icc c d×ˢ Icc a b) (ht:t∉Icc c d)
    (z w θ:ℝ):
    tubeNonstatBase high e L Q j χ ζ FreqMid D E σ q η g ((w,(z,t)),θ)=0:=by
  by_contra hn
  exact ht (hES (tubeNonstatBase_tsupport high e L Q j χ ζ FreqMid D E σ q η g
    (subset_tsupport _ hn)).2).1

theorem tubeEqualEnergyFullRawKernel_zero_output
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (z₀ z₁ R q η g:ℝ) (n:ℕ)
    {a b c d t:ℝ} (hES:tsupport E⊆Icc c d×ˢ Icc a b) (ht:t∉Icc c d) (w:ℝ):
    tubeEqualEnergyFullRawKernel high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g n t w=0:=by
  unfold tubeEqualEnergyFullRawKernel original tubeEqualEnergyFullAngular
  simp only [tubeNonstatBase_zero_output high e L Q j χ ζ FreqMid D E (1/R) q η g hES ht,
    zero_mul,intervalIntegral.integral_zero,mul_zero]

theorem tubeCriticalRawTemporalKernel_zero_output
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (z₀ z₁:ℝ) {δ g₀ G νmax hmax:ℝ} (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax)
    {a b c d t:ℝ} (hES:tsupport E⊆Icc c d×ˢ Icc a b) (ht:t∉Icc c d) (w:ℝ):
    tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i t w=0:=by
  unfold tubeCriticalRawTemporalKernel original tubeCriticalRawBranchAmplitude
  simp only [tubeNonstatBase_zero_output high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g hES ht,
    mul_zero,zero_mul,intervalIntegral.integral_zero]

theorem tubeNonstatRawTemporalKernel_zero_output
    (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (z₀ z₁:ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    {a b c d t:ℝ} (hES:tsupport E⊆Icc c d×ˢ Icc a b) (ht:t∉Icc c d) (w:ℝ):
    tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i t w=0:=by
  unfold tubeNonstatRawTemporalKernel original tubeNonstatRawTemporalAmplitude tubeNonstatPhysicalAngularPoint
  simp only [tubeNonstatBase_zero_output high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g hES ht,
    zero_mul,intervalIntegral.integral_zero,mul_zero]

theorem tube_equal_energy_coefficients_continuousOn
    {b δ q η g z₀ z₁ r:ℝ} (hb:0<b) (hδ:0≤δ) (hsmall:b*δ^2<1)
    (hq:1≤q) (hγ:|η*g|≤δ) (hz:z₀≤z₁) (hr:0<r) (hza:0<z₀-r):
    ContinuousOn (fun z=>highA b ((1/q,η*g),z)) (Icc z₀ z₁) ∧
      ContinuousOn (fun z=>highC b ((1/q,η*g),z)) (Icc z₀ z₁):=by
  obtain ⟨m,hm,hA,hC,hSlope⟩:=tube_temporal_time_controls_dot hb hδ hsmall hz hr hza
  let i:=tubeTemporalBandIndex hq hγ
  exact ⟨fun z hz'=> (hA.smooth i z (collar.inside hr hz')).continuousAt.continuousWithinAt,
    fun z hz'=> (hC.smooth i z (collar.inside hr hz')).continuousAt.continuousWithinAt⟩

/-- Continuous temporal input kernel on the actual closed energy
subtype. Only the time coefficients are extended by clamping; the
raw angular amplitude was already globally continuous in z. -/
theorem tube_original_zero_field_continuous_input {a b z₀ z₁ «λ» t:ℝ}
    (hz:z₀≤z₁) (α γ:ℝ→ℝ)
    (hα:ContinuousOn α (Icc z₀ z₁)) (hγ:ContinuousOn γ (Icc z₀ z₁))
    (H:ℝ→ℝ→ℝ→ℂ) (hH:Continuous (fun p:ℝ×Icc a b=>H p.1 p.2 t)):
    Continuous (fun w:Icc a b=>original z₀ z₁ «λ» 1
      (temporalPhase α γ (fun _ _=>0) 1) H t w):=by
  let cl:ℝ→ℝ:=fun z=>max z₀ (min z₁ z)
  have hcl:Continuous cl:=continuous_const.max (continuous_const.min continuous_id)
  have hclS(z:ℝ):cl z∈Icc z₀ z₁:=⟨le_max_left _ _,max_le hz (min_le_left _ _)⟩
  have hclEq(z:ℝ)(hz':z∈Icc z₀ z₁):cl z=z:=by
    unfold cl
    rw [min_eq_right hz'.2,max_eq_right hz'.1]
  have hA:Continuous (α∘cl):=hα.comp_continuous hcl hclS
  have hC:Continuous (γ∘cl):=hγ.comp_continuous hcl hclS
  let F:Icc a b→ℝ→ℂ:=fun w z=>H z w t*
    wave («λ»*(z-(α∘cl) z*t-(γ∘cl) z*(w:ℝ)))
  have hP:Continuous (fun p:Icc a b×ℝ=>«λ»*(p.2-(α∘cl) p.2*t-(γ∘cl) p.2*(p.1:ℝ))):=
    continuous_const.mul ((continuous_snd.sub ((hA.comp continuous_snd).mul continuous_const)).sub
      ((hC.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst)))
  have hF:Continuous (Function.uncurry F):=
    (hH.comp (continuous_snd.prodMk continuous_fst)).mul (wave_continuous.comp hP)
  have hI:Continuous (fun w:Icc a b=>(«λ»:ℂ)*∫ z in z₀..z₁,F w z):=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF z₀ z₁)
  convert hI using 1
  funext w
  unfold original
  rw [mul_one]
  apply congrArg ((«λ»:ℂ)*·)
  apply intervalIntegral.integral_congr
  intro z hz'
  rw [uIcc_of_le hz] at hz'
  simp only [F,Function.comp_apply,temporalPhase,hclEq z hz',one_pow,mul_one,add_zero]

theorem tube_actual_critical_kernel_continuous_input
    (high:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {δ g₀ G νmax hmax:ℝ} (i:TubeCriticalTemporalIndex δ g₀ G νmax hmax)
    {a b c d z₀ z₁:ℝ} (ha:0<a) (hc:0<c) (hg:i.g≠0)
    (hz:z₀≤z₁) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hα:ContinuousOn (fun z=>highA (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hγ:ContinuousOn (fun z=>highC (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g)):
    ∀ t:ℝ,Continuous (fun w:Icc a b=>tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i t w):=by
  intro t
  by_cases ht:t∈Icc c d
  · exact tube_original_zero_field_continuous_input hz _ _ hα hγ _
      (tube_actual_critical_angular_continuous_input high i.flip e L Q j χ ζ FreqMid D E
        (1/i.R) i.q i.η i.g (tubeCriticalPhysicalMu i) (tubeCriticalTemporalNu i)
        ha (hc.trans_le ht.1) hg hBase)
  · have he:(fun w:Icc a b=>tubeCriticalRawTemporalKernel high e L Q j χ ζ FreqMid D E z₀ z₁ i t w)=
        fun _=>0:=by funext w;exact tubeCriticalRawTemporalKernel_zero_output high e L Q j χ ζ FreqMid D E z₀ z₁ i hES ht w
    rw [he]
    exact continuous_const

theorem tube_actual_nonstat_kernel_continuous_input
    (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {ηmax gmin G νmax rmax:ℝ} (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    {a b c d z₀ z₁:ℝ} (ha:0<a) (hc:0<c) (hg:i.g≠0)
    (hz:z₀≤z₁) (hES:tsupport E⊆Icc c d×ˢ Icc a b)
    (hα:ContinuousOn (fun z=>highA (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hγ:ContinuousOn (fun z=>highC (shearB e) ((1/i.q,i.η*i.g),z)) (Icc z₀ z₁))
    (hBase:Continuous (tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g)):
    ∀ t:ℝ,Continuous (fun w:Icc a b=>tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i t w):=by
  intro t
  by_cases ht:t∈Icc c d
  · exact tube_original_zero_field_continuous_input hz _ _ hα hγ _
      (tube_actual_nonstat_angular_continuous_input high large e L Q j χ ζ FreqMid D E
        i ha (hc.trans_le ht.1) hg hBase)
  · have he:(fun w:Icc a b=>tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i t w)=
        fun _=>0:=by funext w;exact tubeNonstatRawTemporalKernel_zero_output high large e L Q j χ ζ FreqMid D E z₀ z₁ i hES ht w
    rw [he]
    exact continuous_const

#print axioms tubeNonstatBase_zero_output
#print axioms tubeEqualEnergyFullRawKernel_zero_output
#print axioms tubeCriticalRawTemporalKernel_zero_output
#print axioms tubeNonstatRawTemporalKernel_zero_output
#print axioms tube_equal_energy_coefficients_continuousOn
#print axioms tube_original_zero_field_continuous_input
#print axioms tube_actual_critical_kernel_continuous_input
#print axioms tube_actual_nonstat_kernel_continuous_input
end Wigner.Opposing.Tube
