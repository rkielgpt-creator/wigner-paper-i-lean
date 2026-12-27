module
public import WignerOpposingTubeMiddleAngularActualDot
public import WignerOpposingTubeFixedGRadialScalarAdapterDot
public import WignerOpposingTubeActualSignedBandScalarDot

@[expose] public section

/-! Thin fixed-g identity and radial estimate consumer. The actual
SOURCE050 phase equals our author temporal phase. Its continuous
physical amplitude on the compact z-by-angle rectangle justifies the
literal z/θ interchange. No new regime combination or outer signed
radial estimate is asserted. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Filter
open Flandrin.OpposingTemporal Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology Interval

attribute [local instance] Measure.Subtype.measureSpace

theorem tube_middle_phase_physical_dot (e q η g θ z U V : ℝ) :
    tubeMiddlePhaseDot e q η g θ z V U=
      tubeHighOscPhase (shearB e) q η g z U V θ := by
  rw [tube_middle_phase_literal_dot,tubeHighOscPhase]

def tubeMiddleFixedGIntegrandDot (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (R q η g n U V z θ : ℝ) : ℂ :=
  tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g
    ((V,(z,U)),θ) * wave ((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-n*θ)

/-- Joint continuity on the actual compact z,θ rectangle, with no
smoothness assumption on the totalized phase outside its positive
time domain. -/
theorem tube_middle_fixedg_integrand_continuousOn_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d r ηmax G R q η g : ℝ}
    (hz : z₀≤z₁) (hr : 0<r) (hzr : 0<z₀-r) (ha : 0<a) (hc : 0<c)
    (hηmax : 0≤ηmax) (hG : 0≤G)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1)
    (hR : 1≤R) (hq : 1≤q) (hη : 0<η) (hηm : η≤ηmax)
    (hg0 : g≠0) (hgG : |g|≤G) (n U V : ℝ) :
    ContinuousOn (Function.uncurry
      (tubeMiddleFixedGIntegrandDot high e L Q j χ ζ FreqMid D E R q η g n U V))
        (Icc z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)) := by
  have hb : 0<shearB e:=by unfold shearB; positivity
  have hR0 : 0<R:=zero_lt_one.trans_le hR
  have hgδ : |η*g|≤ηmax*G:=by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul hηm hgG (abs_nonneg _) hηmax
  obtain ⟨hσ,hσ2⟩:=tubeNonstatGamma_small hη hηm hG hgG hsmall hsmall2
  have hS:=tubeNonstatBase_smooth high e Q j hL hχ hζ hMid hD hE
    (by linarith : 0<z₀) ha hc hDS
    (hES.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (by positivity : 0<1/R) (zero_lt_one.trans_le hq) hη hg0 hσ hσ2
  obtain ⟨_m,_hm,hA,hC,_hslopes⟩:=tube_temporal_time_controls_dot hb
    (mul_nonneg hηmax hG) hsmall2 hz hr hzr
  let i:=tubeTemporalBandIndex hq hgδ
  have hα : ContinuousOn (fun z=>highA (shearB e) ((1/q,η*g),z)) (Icc z₀ z₁) := by
    intro z hz'
    exact (hA.smooth i z (collar.inside hr hz')).continuousAt.continuousWithinAt
  have hγ : ContinuousOn (fun z=>highC (shearB e) ((1/q,η*g),z)) (Icc z₀ z₁) := by
    intro z hz'
    exact (hC.smooth i z (collar.inside hr hz')).continuousAt.continuousWithinAt
  let S:=Icc z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)
  have hα' : ContinuousOn (fun p : ℝ×ℝ=>highA (shearB e) ((1/q,η*g),p.1)) S :=
    hα.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hγ' : ContinuousOn (fun p : ℝ×ℝ=>highC (shearB e) ((1/q,η*g),p.1)) S :=
    hγ.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hph : ContinuousOn (fun p : ℝ×ℝ=>tubeHighOscPhase (shearB e) q η g p.1 U V p.2) S := by
    unfold tubeHighOscPhase
    exact ((continuous_fst.continuousOn.sub (hα'.mul continuousOn_const)).sub
      (hγ'.mul continuousOn_const)).add
        (continuousOn_const.mul (Real.continuous_cos.comp continuous_snd).continuousOn)
  have hP : ContinuousOn (fun p : ℝ×ℝ=>
      (R*q)*tubeHighOscPhase (shearB e) q η g p.1 U V p.2-n*p.2) S :=
    (continuousOn_const.mul hph).sub (continuousOn_const.mul continuous_snd.continuousOn)
  have hB : Continuous (fun p : ℝ×ℝ=>
      tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g ((V,(p.1,U)),p.2)) :=
    hS.continuous.comp (by fun_prop)
  exact hB.continuousOn.mul (wave_continuous.comp_continuousOn hP)

/-- Exact fixed-g physical order of integration versus the author's
angularly integrated temporal kernel. Both are unnormalized dθ, with
λ=Rq occurring once, n=l+1, and the identical Lebesgue z measure. -/
theorem tube_middle_fixedg_packet_eq_dot
    (high : Bool) (e Q : ℝ) (j l : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d r ηmax G R q η g : ℝ}
    (hz : z₀≤z₁) (hr : 0<r) (hzr : 0<z₀-r) (ha : 0<a) (hc : 0<c)
    (hηmax : 0≤ηmax) (hG : 0≤G)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1)
    (hR : 1≤R) (hq : 1≤q) (hη : 0<η) (hηm : η≤ηmax)
    (hg0 : g≠0) (hgG : |g|≤G) (U V : ℝ) :
    tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
        high e L Q j l χ ζ FreqMid D E R q η g V U=
      tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g
        ((l+1:ℕ):ℝ) U V := by
  let n : ℝ:=((l+1:ℕ):ℝ)
  let T:=2*Real.pi
  have hT : 0≤T:=by dsimp [T]; positivity
  let F:=tubeMiddleFixedGIntegrandDot high e L Q j χ ζ FreqMid D E R q η g n U V
  let μ:Measure ℝ:=volume.restrict (Icc z₀ z₁)
  let ν:Measure ℝ:=volume.restrict (Icc (0:ℝ) T)
  have hCont:=tube_middle_fixedg_integrand_continuousOn_dot high e Q j hL hχ hζ hMid hD hE
    hz hr hzr ha hc hηmax hG hDS hES hsmall hsmall2 hR hq hη hηm hg0 hgG n U V
  have hI : Integrable (Function.uncurry F) (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict]
    exact hCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hZ (f : ℝ→ℂ) : (∫ z in z₀..z₁,f z)=∫ z,f z ∂μ := by
    rw [intervalIntegral.integral_of_le hz,←integral_Icc_eq_integral_Ioc]
  have hΘ (f : ℝ→ℂ) : (∫ θ in (0:ℝ)..2*Real.pi,f θ)=∫ θ,f θ ∂ν :=
    tube_angular_interval_restrict_dot f hT
  have hAngle (θ : ℝ) :
      tubeMiddleAngleKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g n θ U V=
        (↑(R*q):ℂ)*∫ z in z₀..z₁,F z θ := by
    unfold tubeMiddleAngleKernelDot original
    rw [mul_one,mul_left_comm,←intervalIntegral.integral_const_mul]
    apply congrArg ((↑(R*q):ℂ)*·)
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [tube_middle_phase_physical_dot]
    unfold F tubeMiddleFixedGIntegrandDot tubeMiddleTemporalHDot
    rw [show R*q*tubeHighOscPhase (shearB e) q η g z U V θ-n*θ =
      -n*θ+(R*q)*tubeHighOscPhase (shearB e) q η g z U V θ by ring,wave_add]
    ring
  have hPhysical :
      tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
        high e L Q j l χ ζ FreqMid D E R q η g V U =
      (↑(R*q):ℂ)*∫ z : TubeEnergyInterval z₀ z₁,(∫ θ in (0:ℝ)..T,F z θ)
        ∂tubeEnergyMeasure z₀ z₁ := rfl
  rw [hPhysical,tubeMiddleAngularKernelDot]
  simp_rw [show ((l+1:ℕ):ℝ)=n from rfl,hAngle,intervalIntegral.integral_const_mul,hΘ,hZ]
  refine congrArg ((↑(R*q):ℂ)*·) ?_
  refine (integral_subtype_comap (μ:=volume) (s:=Icc z₀ z₁) measurableSet_Icc
    (fun z => ∫ θ in (0:ℝ)..T,F z θ)).trans ?_
  have hθ (z : ℝ) : (∫ θ in (0:ℝ)..T,F z θ) = ∫ θ,F z θ ∂ν := hΘ _
  simp_rw [hθ]
  exact integral_integral_swap (f:=F) hI

/-- The actual middle-angle estimates now meet the literal squared
continuous-input fixed-g consumer. The other angular regimes may use
the same generic author-Lp transfer without duplicating this
physical identity. -/
theorem tube_middle_actual_fixedg_radial_square_of_angular_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1)
    {s K J : ℝ} (hK : 0≤K) (hJ : 0≤J)
    (hbounds : ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
        ∀ (n : ℝ) (f : energy a b),
          let F:=applyKernel (tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E
            z₀ z₁ R q η g n) f
          MemLp F 2 ∧ ltwo F≤K*Real.sqrt (R*q)*‖f‖ ∧
            ltwo F≤J*Real.sqrt q*‖f‖) :
    ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
        ∀ (l : ℕ) (f : C(TubeEnergyInterval a b,ℂ)),
          let B := ∫ u : TubeEnergyInterval c d,
            ‖∫ v : TubeEnergyInterval a b,
              tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
                high e L Q j l χ ζ FreqMid D E R q η g v u*f v ∂tubeEnergyMeasure a b‖^2
              ∂tubeEnergyMeasure c d
          let N := ∫ v : TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b
          B≤(K*Real.sqrt (R*q))^2*N ∧ B≤(J*Real.sqrt q)^2*N := by
  intro R q η g hR hq hqR hRη hη hηm hgm hgG hmid hs' l f
  have hg0 : g≠0:=abs_pos.mp (hgmin.trans_le hgm)
  let B:=tubeMiddleAngularKernelDot high e L Q j χ ζ FreqMid D E z₀ z₁ R q η g ((l+1:ℕ):ℝ)
  have he (U V : ℝ) :
      tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
        high e L Q j l χ ζ FreqMid D E R q η g V U=B U V :=
    tube_middle_fixedg_packet_eq_dot high e Q j l hL hχ hζ hMid hD hE hz hr hzr
      (by linarith : 0<a) (by linarith : 0<c) hηmax hG hDS hES hsmall hsmall2
      hR hq hη hηm hg0 hgG U V
  have hSupport : ∀ t∉Icc c d,∀ w∈Icc a b,B t w=0 := by
    intro t ht w hw
    unfold B tubeMiddleAngularKernelDot
    have hz' (θ : ℝ) := tube_middle_angle_kernel_zero_dot high e L Q j χ ζ FreqMid D E
      z₀ z₁ R q η g ((l+1:ℕ):ℝ) θ hES t ht w hw
    simp_rw [hz']
    simp
  have hh (f : energy a b) := hbounds hR hq hqR hRη hη hηm hgm hgG hmid hs'
    ((l+1:ℕ):ℝ) f
  dsimp only
  simp_rw [he]
  exact ⟨tube_ltwo_to_radial_square_dot (mul_nonneg hK (Real.sqrt_nonneg _)) hSupport
    (fun F=>⟨(hh F).1,(hh F).2.1⟩) f,
    tube_ltwo_to_radial_square_dot (mul_nonneg hJ (Real.sqrt_nonneg _)) hSupport
    (fun F=>⟨(hh F).1,(hh F).2.2⟩) f⟩

/-- Fixed-cutoff convenience form, unchanged mathematical statement. -/
theorem tube_middle_actual_fixedg_radial_square_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2 : high=true→z₁≤2)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ s K J : ℝ,0<s ∧ s≤1 ∧ 0≤K ∧ 0≤J ∧
      ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
        ∀ (l : ℕ) (f : C(TubeEnergyInterval a b,ℂ)),
          let B := ∫ u : TubeEnergyInterval c d,
            ‖∫ v : TubeEnergyInterval a b,
              tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
                high e L Q j l χ ζ FreqMid D E R q η g v u*f v ∂tubeEnergyMeasure a b‖^2
              ∂tubeEnergyMeasure c d
          let N := ∫ v : TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b
          B≤(K*Real.sqrt (R*q))^2*N ∧ B≤(J*Real.sqrt q)^2*N := by
  obtain ⟨s,K,J,hs,hs1,hK,hJ,hbounds⟩:=tube_middle_actual_angular_bounds_dot high e Q j
    hL hχ hχS hζ hMid hD hE hηmax hgmin hG hz hab hcd hr hzr har hcr
    hDS hES hz2 hsmall hsmall2
  refine ⟨s,K,J,hs,hs1,hK,hJ,?_⟩
  exact tube_middle_actual_fixedg_radial_square_of_angular_dot high e Q j
    hL hχ hζ hMid hD hE hηmax hgmin hG hz hr hzr har hcr hDS hES
    hsmall hsmall2 hK hJ hbounds

#print axioms tube_middle_phase_physical_dot
#print axioms tube_middle_fixedg_integrand_continuousOn_dot
#print axioms tube_middle_fixedg_packet_eq_dot
#print axioms tube_middle_actual_fixedg_radial_square_of_angular_dot
#print axioms tube_middle_actual_fixedg_radial_square_dot
end Wigner.Opposing.Tube
end
