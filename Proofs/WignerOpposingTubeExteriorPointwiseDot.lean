module
public import WignerOpposingTubeExteriorActualZDot

@[expose] public section

/-! Literal fixed-g harmonic kernel on the exterior energy cutoffs.
The two integrations in z use ordinary nonstationary IBP with p=1.
Only afterwards is the unnormalized angular integral bounded. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real Filter MeasureTheory
open scoped ContDiff Topology Interval
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
attribute [local instance] Measure.Subtype.measureSpace

def tubeExteriorIntegrandDot (high:Bool) (e L Q:ℝ) (j l:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (R q η g U V z θ:ℝ):ℂ:=
  tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ z *
    wave ((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-((l+1:ℕ):ℝ)*θ)

theorem tube_exterior_integrand_continuous_dot (high:Bool) (e Q:ℝ) (j l:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ) {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {R q η g z₀ z₁ U V:ℝ} (hR:0<R) (hq:0<q) (hη:0<η) (hg:g≠0)
    (hsmall:2*shearB e*|η*g|≤1) (hsmall2:shearB e*(η*g)^2<1)
    (hz₀:0<z₀) (hU:0<U) (hV:0<V):
    ContinuousOn (Function.uncurry (tubeExteriorIntegrandDot high e L Q j l χ ζ FreqMid D E R q η g U V))
      (Icc z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)):=by
  let S:=Icc z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi)
  have hb:0<shearB e:=by unfold shearB;positivity
  have hA:ContinuousOn (fun z=>highA (shearB e) ((1/q,η*g),z)) (Icc z₀ z₁):=by
    intro z hz
    have hp:=tube_band_domain_exact (h:=1/q) hb (hz₀.trans_le hz.1) (show 0<1-shearB e*(η*g)^2 by linarith)
    exact (tube_exterior_band_slice_dot hb hp).1.1.continuousAt.continuousWithinAt
  have hC:ContinuousOn (fun z=>highC (shearB e) ((1/q,η*g),z)) (Icc z₀ z₁):=by
    intro z hz
    have hp:=tube_band_domain_exact (h:=1/q) hb (hz₀.trans_le hz.1) (show 0<1-shearB e*(η*g)^2 by linarith)
    exact (tube_exterior_band_slice_dot hb hp).2.1.continuousAt.continuousWithinAt
  have hα:ContinuousOn (fun p:ℝ×ℝ=>highA (shearB e) ((1/q,η*g),p.1)) S:=
    hA.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hβ:ContinuousOn (fun p:ℝ×ℝ=>highC (shearB e) ((1/q,η*g),p.1)) S:=
    hC.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hP:ContinuousOn (fun p:ℝ×ℝ=>tubeHighOscPhase (shearB e) q η g p.1 U V p.2) S:=by
    unfold tubeHighOscPhase
    exact ((continuous_fst.continuousOn.sub (hα.mul continuousOn_const)).sub
      (hβ.mul continuousOn_const)).add
        (continuousOn_const.mul (Real.continuous_cos.comp continuous_snd).continuousOn)
  have hPh:ContinuousOn (fun p:ℝ×ℝ=>(R*q)*tubeHighOscPhase (shearB e) q η g p.1 U V p.2-
      ((l+1:ℕ):ℝ)*p.2) S:=
    (continuousOn_const.mul hP).sub (continuousOn_const.mul continuous_snd.continuousOn)
  have hBase:ContinuousOn (fun p:ℝ×ℝ=>tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E
      R q η g U V p.2 p.1) S:=by
    intro p hp
    let y:TubeNonstatFreeCoord×ℝ:=((V,(p.1,U)),p.2)
    have hy:y∈tubeNonstatPositive:=⟨hz₀.trans_le hp.1.1,hU,hV⟩
    have hraw:=tubeNonstatRaw_smoothAt high e Q j hL hχ hζ hMid hD hE
      (show 0<1/R by positivity) hq hη hg hsmall hsmall2 hy
    have he:tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g=ᶠ[𝓝 y]
        tubeNonstatRaw high e L Q j χ ζ FreqMid D E (1/R) q η g:=by
      filter_upwards [tubeNonstatPositive_open.mem_nhds hy] with x hx
      simp [tubeNonstatBase,hx]
    exact (((hraw.congr_of_eventuallyEq he).comp p
      (show ContDiffAt ℝ ∞ (fun a:ℝ×ℝ=>((V,(a.1,U)),a.2)) p by fun_prop)).continuousAt).continuousWithinAt
  exact hBase.mul (wave_continuous.comp_continuousOn hPh)

/-- Fubini with the exact original time-energy comap, and no additional
angular normalization. -/
theorem tube_exterior_packet_order_dot (high:Bool) (e L Q:ℝ) (j l:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    {R q η g U V z₀ z₁:ℝ} (hz:z₀≤z₁)
    (hF:ContinuousOn (Function.uncurry (tubeExteriorIntegrandDot high e L Q j l
      χ ζ FreqMid D E R q η g U V)) (Icc z₀ z₁×ˢ Icc (0:ℝ) (2*Real.pi))):
    tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
      high e L Q j l χ ζ FreqMid D E R q η g V U=
        ((R*q:ℝ):ℂ)*(∫ θ in 0..2*Real.pi,∫ z in z₀..z₁,
          tubeExteriorIntegrandDot high e L Q j l χ ζ FreqMid D E R q η g U V z θ):=by
  let F:=tubeExteriorIntegrandDot high e L Q j l χ ζ FreqMid D E R q η g U V
  let T:=2*Real.pi
  have hT:0≤T:=by dsimp [T];positivity
  let μ:Measure ℝ:=volume.restrict (Icc z₀ z₁)
  let ν:Measure ℝ:=volume.restrict (Icc (0:ℝ) T)
  have hI:Integrable (Function.uncurry F) (μ.prod ν):=by
    unfold μ ν; rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hZ(f:ℝ→ℂ):(∫ z in z₀..z₁,f z)=∫ z,f z ∂μ:=by
    rw [intervalIntegral.integral_of_le hz,←integral_Icc_eq_integral_Ioc]
  have hΘ(f:ℝ→ℂ):(∫ θ in (0:ℝ)..T,f θ)=∫ θ,f θ ∂ν:=by
    rw [intervalIntegral.integral_of_le hT,←integral_Icc_eq_integral_Ioc]
  change ((R*q:ℝ):ℂ)*(∫ z:TubeEnergyInterval z₀ z₁,
      (∫ θ in (0:ℝ)..T,F z θ) ∂tubeEnergyMeasure z₀ z₁)=
    ((R*q:ℝ):ℂ)*(∫ θ in (0:ℝ)..T,∫ z in z₀..z₁,F z θ)
  simp_rw [hΘ,hZ]
  congr 1
  refine (integral_subtype_comap (μ:=volume) (measurableSet_Icc (a:=z₀) (b:=z₁))
    (fun z => ∫ θ, F z θ ∂ν)).trans ?_
  exact integral_integral_swap hI

/-- Exact exterior cutoff choice before the actual cutoff functions.
The N=2 pointwise bound is uniform in all positive energies, scales
and degrees; it includes the λ prefactor in the Packet (but the
separate physical πP and signed g integration remain outside). -/
theorem tube_exterior_actual_fixedg_pointwise_dot (high:Bool) (e Q:ℝ) (j:ℕ)
    {ηmax gmin G z₀ z₁:ℝ} (hηmax:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hz₀:0<z₀) (hz:z₀≤z₁)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1):
    ∃ a₀ a₁:ℝ,0<a₀ ∧ a₀<a₁ ∧
      ∀ {L:ℝ},0<L→∀ {χ:ℝ→ℂ},ContDiff ℝ ∞ χ→
      tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e))→
      ∀ {ζ:ℝ→ℝ},LowPlateauDot ζ→∀ {FreqMid:ℝ→ℝ},ContDiff ℝ ∞ FreqMid→
      ∀ {D E:ℝ×ℝ→ℝ},ContDiff ℝ ∞ D→ContDiff ℝ ∞ E→
      tsupport D⊆Icc z₀ z₁×ˢ univ→(∀ p,|E p|≤1)→
      (∀ U V,0<U→0<V→E (U,V)≠0→U+V≤a₀∨a₁≤U+V)→
      ∃ J c:ℝ,0<J ∧0<c ∧∀ {R q η g:ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
        0<η→η≤ηmax→gmin≤|g|→|g|≤G→
        ∀ l:ℕ,∀ U V:ℝ,0<U→0<V→
        ‖tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
          high e L Q j l χ ζ FreqMid D E R q η g V U‖≤
          J/(R*q)*Real.exp (-c*(U+V)):=by
  let b:=shearB e
  have hb:0<b:=by unfold b shearB; positivity
  obtain ⟨m,B,hm,hB,hPhase⟩:=tube_exterior_band_jets_dot hb
    (mul_nonneg hηmax hG) hsmall2 hz₀ hz
  let a₀:=1/(2*B)
  let a₁:=max 1 (2/m)
  have ha₀:0<a₀:=by unfold a₀; positivity
  have ha₁:a₀<a₁:=by
    have hsmall':a₀≤1/2:=by
      unfold a₀
      apply (div_le_iff₀ (by positivity : 0<2*B)).2
      linarith
    exact hsmall'.trans_lt ((by norm_num : (1/2:ℝ)<1).trans_le (le_max_left _ _))
  refine ⟨a₀,a₁,ha₀,ha₁,?_⟩
  intro L hL χ hχ hχS ζ hζ FreqMid hMid D E hD hE hDS hE1 hExterior
  obtain ⟨A,c,hA,hc,hJets⟩:=tube_exterior_actual_z_jets_dot high e Q j hηmax hgmin hG
    hz₀ hz hsmall hsmall2 hL hχ hχS hζ hMid hD hE hE1
  let K:=oscCost z₀ z₁ (min (1/4) (m/4)) B A
  have hK:0≤K:=oscCost_nonneg _ _ _ _ hA.le
  let J:=1+2*Real.pi*K
  have hJ:0<J:=by unfold J; positivity
  refine ⟨J,c,hJ,hc,?_⟩
  intro R q η g hR hq hRet hRη hη hηm hgm hgG l U V hU hV
  have hR0:=zero_lt_one.trans_le hR
  have hq0:=zero_lt_one.trans_le hq
  have hΛ:0<R*q:=by positivity
  let F:=tubeExteriorIntegrandDot high e L Q j l χ ζ FreqMid D E R q η g U V
  by_cases hE0:E (U,V)=0
  · have hbase(z θ:ℝ):tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ z=0:=by
      unfold tubeExteriorZBaseDot tubeNonstatBase
      split
      · exact tubeNonstatRaw_zero_E high e L Q j χ ζ FreqMid D E (1/R) q η g ((V,(z,U)),θ) hE0
      · rfl
    unfold tubeHighFixedGPacketValueDot
    unfold tubeExteriorZBaseDot at hbase
    simp only [hbase,zero_mul,intervalIntegral.integral_zero,integral_zero,mul_zero,norm_zero]
    positivity
  · have hEout:=hExterior U V hU hV hE0
    have hg0:g≠0:=abs_pos.mp (hgmin.trans_le hgm)
    have hgabs:|η*g|≤ηmax*G:=by rw [abs_mul,abs_of_pos hη]; exact mul_le_mul hηm hgG (abs_nonneg _) hηmax
    have hs1:2*b*|η*g|≤1:=(mul_le_mul_of_nonneg_left hgabs (by positivity)).trans hsmall
    have hs2:b*(η*g)^2<1:=by
      have ht:(η*g)^2≤(ηmax*G)^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgabs 2
      exact (mul_le_mul_of_nonneg_left ht hb.le).trans_lt hsmall2
    have hCont:=tube_exterior_integrand_continuous_dot (z₁:=z₁) high e Q j l hL hχ hζ hMid hD hE
      hR0 hq0 hη hg0 hs1 hs2 hz₀ hU hV
    have hOrd:=tube_exterior_packet_order_dot high e L Q j l χ ζ FreqMid D E hz hCont
    let W:=Real.exp (-c*(U+V))
    have hW:0<W:=Real.exp_pos _
    have hTime(θ:ℝ):‖∫ z in z₀..z₁,F z θ‖≤K*W/(R*q)^2:=by
      let H:=tubeExteriorZBaseDot high e L Q j χ ζ FreqMid D E R q η g U V θ
      have hSm(z:ℝ)(hz':z∈Icc z₀ z₁):ContDiffAt ℝ ∞ H z ∧
          ∀ k:ℕ,k≤2→‖iteratedDeriv k H z‖≤A*W:=
        hJets hR hq hRet hRη hη hηm hgm hgG hU hV θ z hz'
      obtain ⟨h0,h1,hd0,hd1⟩:=tube_exterior_base_endpoint_zero_dot high e L Q j χ ζ FreqMid D E
        (R:=R) (q:=q) (η:=η) (g:=g) (U:=U) (V:=V) θ hDS
        (hSm z₀ ⟨le_rfl,hz⟩).1 (hSm z₁ ⟨hz,le_rfl⟩).1
      have hP(z:ℝ)(hz':z∈Icc z₀ z₁):=hPhase
        (h:=1/q) (γ:=η*g) (z:=z)
        (show 1/q∈Icc 0 1 from ⟨by positivity,(div_le_one hq0).2 hq⟩) hgabs hz'
      have hBnd:=tube_exterior_time_twice_dot (b:=b) (q:=q) (η:=η) (g:=g)
        (U:=U) (V:=V) (θ:=θ) (Λ:=R*q) (C:=A*W) (m:=m) (B:=B) (l+1)
        hΛ hz hm hB (by positivity) hU.le hV.le hEout hP hSm h0 h1 hd0 hd1
      have hCost:oscCost z₀ z₁ (min (1/4) (m/4)) B (A*W)=K*W:=by
        unfold K oscCost
        ring
      rw [hCost] at hBnd
      apply hBnd.trans
      apply div_le_div_of_nonneg_left (mul_nonneg hK hW.le) (by positivity)
      apply pow_le_pow_left₀ hΛ.le
      nlinarith only [mul_nonneg hΛ.le (add_nonneg hU.le hV.le)]
    have hAngle:‖∫ θ in 0..2*Real.pi,∫ z in z₀..z₁,F z θ‖≤
        K*W/(R*q)^2*(2*Real.pi):=by
      have h:=intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=0) (b:=2*Real.pi) (fun θ _=>hTime θ)
      simpa only [sub_zero,abs_of_nonneg (show 0≤2*Real.pi by positivity)] using h
    rw [hOrd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΛ]
    calc
      _≤R*q*(K*W/(R*q)^2*(2*Real.pi)):=mul_le_mul_of_nonneg_left hAngle hΛ.le
      _=2*Real.pi*K/(R*q)*W:=by field_simp [hΛ.ne']
      _≤J/(R*q)*W:=mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by unfold J; linarith) hΛ.le) hW.le

#print axioms tube_exterior_integrand_continuous_dot
#print axioms tube_exterior_packet_order_dot
#print axioms tube_exterior_actual_fixedg_pointwise_dot
end Wigner.Opposing.Tube
