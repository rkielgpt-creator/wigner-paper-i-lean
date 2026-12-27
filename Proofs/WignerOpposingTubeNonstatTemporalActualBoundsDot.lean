module
public import WignerOpposingTubeNonstatPhysicalAngularIdentityDot
@[expose] public section

/-! The literal high/intermediate nonstationary temporal operator.
Use the native general Local.unit estimate with actual rationalized
time coefficients and with field identically zero. Its angular
decay normalization is restored as a scalar of BOTH the kernel
and the L² output, not absorbed in an index-dependent constant. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open Flandrin.OpposingTemporal.Stationary Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

def tubeNonstatTemporalAlpha (b:ℝ) {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (z:ℝ):ℝ:=
  highA b ((1/i.q,i.η*i.g),z)

def tubeNonstatTemporalGamma (b:ℝ) {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (z:ℝ):ℝ:=
  highC b ((1/i.q,i.η*i.g),z)

def tubeNonstatTemporalPhase (b:ℝ) {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):ℝ→ℝ→ℝ→ℝ:=
  temporalPhase (tubeNonstatTemporalAlpha b i) (tubeNonstatTemporalGamma b i) (fun _ _=>0) 1

theorem tubeNonstatTemporalDetuning_bound
    {high large:Bool} {ηmax gmin G νmax rmax:ℝ} (_hG:0≤G)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    |i.η*i.g|≤ηmax*G:=by
  rw [abs_mul,abs_of_pos i.hη]
  exact mul_le_mul i.hηmax i.hgmax (abs_nonneg _) (i.hη.le.trans i.hηmax)

def tubeNonstatTemporalTimeIndex {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (hG:0≤G) (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    TubeTemporalParam (ηmax*G):=
  tubeTemporalBandIndex i.hq (tubeNonstatTemporalDetuning_bound hG i)

def tubeNonstatRawTemporalAmplitude (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (z w t:ℝ):ℂ:=
  ∫ θ in 0..2*Real.pi,tubeNonstatPhysicalAngularPoint high large e L Q j χ ζ FreqMid D E i (w,(z,t)) θ

def tubeNonstatRawTemporalKernel (high large:Bool) (e L Q:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (z₀ z₁:ℝ)
    {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):ℝ→ℝ→ℂ:=
  original z₀ z₁ (i.R*i.q) 1 (tubeNonstatTemporalPhase (shearB e) i)
    (tubeNonstatRawTemporalAmplitude high large e L Q j χ ζ FreqMid D E i)

theorem tubeNonstatRawTemporalKernel_exact
    (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (z₀ z₁:ℝ)
    {a b c d ηmax gmin G νmax rmax:ℝ} (hε:0<ε)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hE:tsupport E⊆Icc c d×ˢ Icc a b)
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax) (t w:ℝ):
    tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i t w=
      (( (i.q^2/tubeNonstatMu i)^2:ℝ):ℂ)*
        original z₀ z₁ (i.R*i.q) 1 (tubeNonstatTemporalPhase (shearB e) i)
          (tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i) t w:=by
  let s:=(( (i.q^2/tubeNonstatMu i)^2:ℝ):ℂ)
  unfold tubeNonstatRawTemporalKernel original
  have heq:(fun z:ℝ=>tubeNonstatRawTemporalAmplitude high large e L Q j χ ζ FreqMid D E i z w t*
      wave ((i.R*i.q)*tubeNonstatTemporalPhase (shearB e) i z w t))=
    (fun z:ℝ=>s*(tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i z w t*
      wave ((i.R*i.q)*tubeNonstatTemporalPhase (shearB e) i z w t))):=by
    funext z
    unfold tubeNonstatRawTemporalAmplitude
    rw [tubeNonstatPhysicalAngular_integral_exact high large e L Q ε j χ ζ FreqMid D E
      hε hεa hεc hE i (w,(z,t))]
    rw [Complex.real_smul]
    change s*tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i z w t*_ =_
    ring
  rw [heq,intervalIntegral.integral_const_mul]
  ring

/-- A scalar factor of the actual author temporal kernel passes
through the actual input integral on the energy subtype. -/
theorem tube_temporal_applyKernel_const_mul {a b:ℝ}
    (s:ℂ) (K:ℝ→ℝ→ℂ) (f:energy a b):
    applyKernel (fun t w=>s*K t w) f=fun t=>s*applyKernel K f t:=by
  funext t
  unfold applyKernel
  simp only [mul_assoc,integral_const_mul]

theorem tube_temporal_ltwo_real_mul (s:ℝ) (h:ℝ→ℂ):
    ltwo (fun t=>(s:ℂ)*h t)=|s| *ltwo h:=by
  unfold ltwo
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_abs]

/-- Actual physical nonstationary raw angular temporal bounds, both
rough and refined. Constants are uniform in every actual family
index (including n, R, q, η, g). The decay of the angular integral
is the true outside factor (q²/μ)². -/
theorem tube_actual_nonstat_temporal_bounds
    (high large:Bool) (e Q ε:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    (hχS:tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d r ηmax gmin G νmax rmax:ℝ}
    (hb:0<shearB e) (hr:0<r) (hza:0<z₀-r) (haa:0<a-r) (hca:0<c-r)
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hab:a≤b) (hcd:c≤d) (hz:z₀≤z₁)
    (hDS:tsupport D⊆Icc z₀ z₁×ˢ univ) (hES:tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2:high=true→z₁≤2)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    (hε:0<ε) (hνmax:νmax<gmin*ε/4)
    (hεa:2*ε≤a) (hεc:2*ε≤c) (hrmax:rmax*(G*Real.sqrt d*Real.sqrt b)≤1/2):
    let ι:=TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax
    ∃ K J:ℝ,0≤K ∧ 0≤J ∧∀ i:ι,∀ f:energy a b,
      let F:=applyKernel (tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i) f
      MemLp F 2 ∧ ltwo F≤K*Real.sqrt (i.R*i.q)*(i.q^2/tubeNonstatMu i)^2*‖f‖ ∧
      ltwo F≤J*Real.sqrt i.q*(i.q^2/tubeNonstatMu i)^2*‖f‖:=by
  intro ι
  have hz₀:0<z₀:=by linarith
  have ha:0<a:=by linarith
  have hc:0<c:=by linarith
  obtain ⟨C,hC,hPacket⟩:=tube_actual_nonstat_temporal_packet high large e Q ε j hL hχ hχS hζ hMid hD hE
    hz₀ ha hc hη hgmin hG hab hcd hz hDS hES hz2 hsmall hsmall2 hε hνmax hεa hεc hrmax
  obtain ⟨m,A,s,hTD,hCurve⟩:=tube_temporal_unit_timeData_dot hb (mul_nonneg hη hG) hsmall2 hab hcd hz hr hza
  obtain ⟨ε₀,hε₀,hUnit⟩:=unit s (by linarith [s.one] : 0≤A+1)
  let κ:ι→TubeTemporalParam (ηmax*G):=tubeNonstatTemporalTimeIndex hG
  have hα:(tubeTemporalA (shearB e)∘κ)=tubeNonstatTemporalAlpha (shearB e):=by
    funext i z
    rfl
  have hγ:(tubeTemporalC (shearB e)∘κ)=tubeNonstatTemporalGamma (shearB e):=by
    funext i z
    rfl
  have hT:TimeData s (fun _:ι=>1) (tubeNonstatTemporalAlpha (shearB e)) (tubeNonstatTemporalGamma (shearB e)):=by
    have h:=tube_temporal_TimeData_pre_dot hTD κ
    rw [hα,hγ] at h
    exact h
  have hCur:Curve z₀ z₁ r (fun _:ι=>1) (tubeNonstatTemporalAlpha (shearB e)) (A+1):=by
    have h:=tube_temporal_Curve_pre_dot hCurve κ
    rw [hα] at h
    exact h
  obtain ⟨s₀,hs₀,hs₀one,hField⟩:=tube_temporal_middle_smallField_dot
    (b:=b) (d:=d) (g₀:=gmin) (G:=G) haa hca hε₀
  have hSF:SmallField a b c d r (fun (_:ι) (_ _:ℝ)=>0) ε₀:=by
    have h:=hField ι (fun i=>i.g) (fun _=>0) (fun _=>0)
      (fun i=>tubeNonstatActualSignedG_mem i hgmin) (fun _=>⟨le_rfl,by positivity⟩)
      (fun _=>⟨le_rfl,hs₀.le⟩)
    simpa [tubeTemporalMiddlePhase] using h
  obtain ⟨K,J,hEst⟩:=hUnit ι (tubeNonstatTemporalAlpha (shearB e)) (tubeNonstatTemporalGamma (shearB e))
    (fun _ _ _=>0) hT hCur hSF C
  refine ⟨max 0 K,max 0 J,le_max_left _ _,le_max_left _ _,?_⟩
  intro i f
  let H:=tubeNonstatActualTemporalAmplitude high large e L Q ε j χ ζ FreqMid D E i
  let T:=original z₀ z₁ (i.R*i.q) 1 (tubeNonstatTemporalPhase (shearB e) i) H
  let sA:ℝ:=(i.q^2/tubeNonstatMu i)^2
  have hsA:0≤sA:=sq_nonneg _
  have hEclosed:tsupport E⊆Icc c d×ˢ Icc a b:=hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hRaw:tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i=
      fun t w=>(sA:ℂ)*T t w:=by
    funext t w
    exact tubeNonstatRawTemporalKernel_exact high large e L Q ε j χ ζ FreqMid D E z₀ z₁
      hε hεa hεc hEclosed i t w
  have hN:=hEst i i.q (i.R*i.q) H (hPacket i).2 f
  change MemLp (applyKernel T f) 2 ∧
    ltwo (applyKernel T f)≤K*(Real.sqrt (i.R*i.q)*1)*‖f‖ ∧
    ltwo (applyKernel T f)≤J*Real.sqrt i.q*‖f‖ at hN
  change MemLp (applyKernel (tubeNonstatRawTemporalKernel high large e L Q j χ ζ FreqMid D E z₀ z₁ i) f) 2 ∧ _ ∧ _
  rw [hRaw,tube_temporal_applyKernel_const_mul]
  refine ⟨?_,?_,?_⟩
  · exact hN.1.const_smul (sA:ℂ)
  · rw [tube_temporal_ltwo_real_mul,abs_of_nonneg hsA]
    have hn:=mul_le_mul_of_nonneg_left hN.2.1 hsA
    have hK:=mul_le_mul_of_nonneg_right (le_max_right 0 K) (Real.sqrt_nonneg (i.R*i.q))
    have hK':=mul_le_mul_of_nonneg_right hK (norm_nonneg f)
    calc
      _≤sA*(K*(Real.sqrt (i.R*i.q)*1)*‖f‖):=hn
      _=sA*(K*Real.sqrt (i.R*i.q)*‖f‖):=by ring
      _≤sA*((max 0 K)*Real.sqrt (i.R*i.q)*‖f‖):=mul_le_mul_of_nonneg_left hK' hsA
      _=_:=by ring
  · rw [tube_temporal_ltwo_real_mul,abs_of_nonneg hsA]
    have hJ:=mul_le_mul_of_nonneg_right (le_max_right 0 J) (Real.sqrt_nonneg i.q)
    have hJ':=mul_le_mul_of_nonneg_right hJ (norm_nonneg f)
    calc
      _≤sA*(J*Real.sqrt i.q*‖f‖):=mul_le_mul_of_nonneg_left hN.2.2 hsA
      _≤sA*((max 0 J)*Real.sqrt i.q*‖f‖):=mul_le_mul_of_nonneg_left hJ' hsA
      _=_:=by ring

#print axioms tubeNonstatTemporalDetuning_bound
#print axioms tubeNonstatRawTemporalKernel_exact
#print axioms tube_temporal_applyKernel_const_mul
#print axioms tube_temporal_ltwo_real_mul
#print axioms tube_actual_nonstat_temporal_bounds
end Wigner.Opposing.Tube
