module
public import WignerOpposingTubeActualSignedBandScalarDot
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Actual continuous Cartesian coefficient representatives

The radial harmonic API requests continuous maps on all real energies.
This module supplies them from the actual Gaussian chart on a positive
energy rectangle: extend only the energy coordinates by max with the
positive lower endpoints. This changes no value on the physical shell.
No arbitrary coefficient kernel or continuity assumption is needed.
The physical time, delta branch, denominator and actual masks are
continuous with the same positive chart guards as SOURCE050. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Complex Set MeasureTheory
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tubeHighFrequency_ne_dot {σ τ:ℝ} (hσ:0<σ) :
    frequency σ τ≠0 := by
  intro h
  have hr:=congrArg Complex.re h
  simp [frequency] at hr
  exact hσ.ne' hr

theorem tubeHighDelta_slit_dot {e σ τ t:ℝ} (hσ:0<σ) (hτ:0<τ):
    delta (shearB e) (frequency σ τ) t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  rw [delta_im]
  have hb:0<shearB e:=by unfold shearB;positivity
  positivity

theorem tubeHighDenominator_ne_dot {e σ τ t:ℝ}
    (hσ:0<σ) (hτ:0<τ) (ht:0<t):
    denominator e (frequency σ τ) t≠0:=by
  by_cases he:e=0
  · subst e
    unfold denominator
    simp only [Complex.ofReal_zero,zero_pow (by decide : 2≠0),zero_mul,zero_add]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')
  · intro h
    have him:=congrArg Complex.im h
    have hid:(denominator e (frequency σ τ) t).im=2*e^2*σ*τ:=by
      simp [denominator,frequency,pow_two,Complex.mul_re,Complex.mul_im]
      ring
    rw [hid,Complex.zero_im] at him
    have hp:0<2*e^2*σ*τ:=by positivity
    exact hp.ne' him

section Coeff
variable {G Z : Type*} [MetricSpace G] [MetricSpace Z]
variable {a c:ℝ}

set_option maxHeartbeats 450000 in
/-- These two exact continuous maps extend the literal fixed-band
Cartesian scalar and cross coefficient, not an oscillatory integral. -/
theorem tubeHighLiteralBandCoefficients_exist_dot
    (gcoord:C(G,ℝ)) (zcoord:C(Z,ℝ))
    (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ)
    {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E)
    {R q η:ℝ} (hR:0<R) (hq:0<q) (hη:0<η)
    (ha:0<a) (hc:0<c) (hg:∀g:G,gcoord g≠0) (hz:∀z:Z,0<zcoord z)
    (hsmall:∀g:G,2*shearB e*|η*gcoord g|≤1)
    (hsmall2:∀g:G,shearB e*(η*gcoord g)^2<1)
    (b d:ℝ):
    ∃ A C:C((G×Z)×(ℝ×ℝ),ℂ),
      tubeHighLiteralBandCoefficientsDot gcoord zcoord high e L Q j χ ζ FreqMid D E
        R q η A C a b c d := by
  let g:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>gcoord p.1.1
  let z:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>zcoord p.1.2
  let u:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>max c p.2.2
  let v:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>max a p.2.1
  let t:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>tubeNonstatPhysicalTime e q η (g p) (z p)
  let β:=shearB e
  let σ:=1/R
  let τ:((G×Z)×(ℝ×ℝ))→ℝ:=fun p=>q*z p
  let S:=R*q^2
  let s:((G×Z)×(ℝ×ℝ))→ℂ:=fun p=>frequency σ (τ p)
  have hσ:0<σ:=by dsimp [σ];positivity
  have hβ:0<β:=by dsimp [β,shearB];positivity
  have hτ:∀p:((G×Z)×(ℝ×ℝ)),0<τ p:=fun p=>mul_pos hq (hz p.1.2)
  have hgC:Continuous g:=gcoord.continuous.comp (continuous_fst.comp continuous_fst)
  have hzC:Continuous z:=zcoord.continuous.comp (continuous_snd.comp continuous_fst)
  have huC:Continuous u:=by dsimp [u];fun_prop
  have hvC:Continuous v:=by dsimp [v];fun_prop
  have htC:Continuous t:=by
    unfold t tubeNonstatPhysicalTime highRad
    fun_prop
  have ht:∀p:((G×Z)×(ℝ×ℝ)),0<t p:=by
    intro p
    have hp:((v p,(z p,u p)),0)∈tubeNonstatPositive:=by
      refine ⟨hz p.1.2,?_,?_⟩
      · exact hc.trans_le (le_max_left _ _)
      · exact ha.trans_le (le_max_left _ _)
    exact (tubeNonstatPhysicalDetune_exact (e:=e) hσ hq hη (hg p.1.1)
      (hsmall p.1.1) (hsmall2 p.1.1) hp).1
  have hτC:Continuous τ:=by dsimp [τ];fun_prop
  have hsC:Continuous s:=by unfold s frequency;fun_prop
  have hsN:∀p:((G×Z)×(ℝ×ℝ)),s p≠0:=fun _=>tubeHighFrequency_ne_dot hσ
  let x:((G×Z)×(ℝ×ℝ))→TubeHighJointCoord:=fun p=>tubePhysicalChartPoint σ q η (g p) (z p) (u p) (v p) 0
  have hxC:Continuous x:=by
    apply continuous_pi
    intro i
    simp_rw [x,tubePhysicalChartPoint_eq]
    fin_cases i <;> simp <;> fun_prop
  have hx:MapsTo x univ (tubeHighChartOpen e):=by
    intro p _
    have hp:((v p,(z p,u p)),0)∈tubeNonstatPositive:=by
      refine ⟨hz p.1.2,?_,?_⟩
      · exact hc.trans_le (le_max_left _ _)
      · exact ha.trans_le (le_max_left _ _)
    exact tubeNonstatPhysicalChart_safe (e:=e) hσ hq hη (hg p.1.1)
      (hsmall p.1.1) (hsmall2 p.1.1) hp
  have hM0:ContDiffOn ℝ ∞ (tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1))
      (tubeHighChartOpen e):=
    tubeActualHighMask_smooth high e Q hL hζ hMid hD hE
      (show ContDiff ℝ ∞ (fun _:ℝ=>(1:ℝ)) from contDiff_const)
  have hM:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>tubeActualHighMask high e L Q ζ FreqMid D E
      (fun _=>1) (x p)):=
    hM0.continuousOn.comp_continuous hxC (fun p=>hx (mem_univ p))
  have hδ:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>delta β (s p) (t p)):=by unfold delta;fun_prop
  have hδPow:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>(delta β (s p) (t p))^((j:ℂ)/2)):=
    hδ.cpow continuous_const (fun p=>tubeHighDelta_slit_dot (e:=e) hσ (hτ p))
  have hDen:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>denominator e (s p) (t p)):=by
    unfold denominator;fun_prop
  have hDenN:∀p:((G×Z)×(ℝ×ℝ)),denominator e (s p) (t p)≠0:=
    fun p=>tubeHighDenominator_ne_dot hσ (hτ p) (ht p)
  have hWeight:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>tubeWeight e σ (τ p) (t p) R j):=by
    unfold tubeWeight
    change Continuous (fun p:((G×Z)×(ℝ×ℝ))=>(e:ℂ)*Complex.exp (s p*(R:ℂ))*
      (delta β (s p) (t p))^((j:ℂ)/2)/((Real.pi:ℂ)*denominator e (s p) (t p)))
    exact ((continuous_const.mul (Complex.continuous_exp.comp (hsC.mul continuous_const))).mul hδPow).div
      (continuous_const.mul hDen) (fun p=>mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (hDenN p))
  have hInv:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>(s p)⁻¹):=hsC.inv₀ hsN
  have hA0:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>coeffA β (s p) (t p)):=by
    unfold coeffA uMinus;fun_prop
  have hB0:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>coeffB β (s p) (t p)):=by
    unfold coeffB uPlus;fun_prop
  have hC0:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>coeffC β (s p) (t p)):=by
    unfold coeffC uMinus uPlus;fun_prop
  have hJac:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>4*β*q*z p/t p):=
    (by fun_prop : Continuous (fun p:((G×Z)×(ℝ×ℝ))=>4*β*q*z p)).div htC (fun p=>(ht p).ne')
  have hRadialPref:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>
      (4*(Real.pi:ℂ)*(β:ℂ)*s p)^(-2:ℤ)):=
    (show Continuous (fun p:((G×Z)×(ℝ×ℝ))=>4*(Real.pi:ℂ)*(β:ℂ)*s p) from by fun_prop).zpow₀ (-2)
      (fun p=>Or.inl (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr hβ.ne')) (hsN p)))
  have hChi:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>χ (t p-center β (τ p))):=
    hχ.continuous.comp (by unfold center;fun_prop)
  have hA:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E
      R q η (g p) (z p) (t p) (u p) (v p)):=by
    unfold tubeHighCartesianBandCoeff
    change Continuous (fun p:((G×Z)×(ℝ×ℝ))=>tubeWeight e σ (τ p) (t p) R j*
      (4*(Real.pi:ℂ)*(β:ℂ)*s p)^(-2:ℤ)*
      ((4*β*q*z p/t p:ℝ):ℂ)*(q:ℂ)*(η:ℂ)*(S:ℂ)^2*
      χ (t p-center β (τ p))*
      tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1) (x p)*
      Complex.exp (-coeffA β (s p) (t p)*((S*u p:ℝ):ℂ)-
        coeffB β (s p) (t p)*((S*v p:ℝ):ℂ)))
    apply Continuous.mul
    · apply Continuous.mul _ hM
      apply Continuous.mul _ hChi
      apply Continuous.mul _ continuous_const
      apply Continuous.mul _ continuous_const
      apply Continuous.mul _ continuous_const
      exact (hWeight.mul hRadialPref).mul (Complex.continuous_ofReal.comp hJac)
    · exact Complex.continuous_exp.comp
        ((hA0.neg.mul (Complex.continuous_ofReal.comp (continuous_const.mul huC))).sub
          (hB0.mul (Complex.continuous_ofReal.comp (continuous_const.mul hvC))))
  have hC:Continuous (fun p:((G×Z)×(ℝ×ℝ))=>tubeHighCartesianBandCross e R q (z p) (t p)):=by
    unfold tubeHighCartesianBandCross
    change Continuous (fun p:((G×Z)×(ℝ×ℝ))=>(S:ℂ)*coeffC β (s p) (t p))
    exact continuous_const.mul hC0
  let A:C(((G×Z)×(ℝ×ℝ)),ℂ):=⟨fun p=>tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E
      R q η (g p) (z p) (t p) (u p) (v p),hA⟩
  let C:C(((G×Z)×(ℝ×ℝ)),ℂ):=⟨fun p=>tubeHighCartesianBandCross e R q (z p) (t p),hC⟩
  refine ⟨A,C,?_⟩
  intro g₀ z₀ v₀ u₀
  constructor
  · change tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E
      R q η (gcoord g₀) (zcoord z₀)
      (tubeNonstatPhysicalTime e q η (gcoord g₀) (zcoord z₀))
      (max c (u₀:ℝ)) (max a (v₀:ℝ))=_
    rw [max_eq_right u₀.property.1,max_eq_right v₀.property.1]
  · rfl
end Coeff


/-- Eliminate the coefficient-map input from the concrete signed-annulus
bound. Only the actual fixed-g oscillatory Packet estimate remains. -/
theorem tubeHighLiteralSignedAnnulusBand_actual_coeff_bound_dot
    {g₀ G z₀ z₁ a b c d:ℝ}
    (hg₀:0<g₀) (hG:g₀≤G) (hz₀:0<z₀)
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D E:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D) (hE:ContDiff ℝ ∞ E) {R q η:ℝ}
    (hR:0<R) (hq:0<q) (hη:0<η)
    (hsmall:2*shearB e*(η*G)≤1)
    (hsmall2:shearB e*(η*G)^2<1)
    {M:ℝ} (hM:0≤M)
    (hPacket:∀ l:ℕ,∀ g:TubeSignedGDomainDot g₀ G,
      ∀ f:C(TubeEnergyInterval a b,ℂ),
      (∫ u:TubeEnergyInterval c d,
        ‖∫ v:TubeEnergyInterval a b,
          tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
            high e L Q j l χ ζ FreqMid D E R q η (g:ℝ) v u * f v ∂tubeEnergyMeasure a b‖^2
          ∂tubeEnergyMeasure c d) ≤
        M^2*(∫ v,‖f v‖^2 ∂tubeEnergyMeasure a b)) :
    ∃ A C:C((TubeSignedGDomainDot g₀ G×TubeEnergyInterval z₀ z₁)×(ℝ×ℝ),ℂ),
      tubeHighLiteralBandCoefficientsDot (tubeSignedGCoordDot g₀ G)
        (tubeBandZCoordDot z₀ z₁) high e L Q j χ ζ FreqMid D E
        R q η A C a b c d ∧
      ∀ (f h:TubeE4→ℂ), Continuous f → Continuous h →
        ‖tubePhysicalBandPair (a:=a) (b:=b) (c:=c) (d:=d)
          ((tubeSignedGMeasureDot g₀ G).prod (tubeEnergyMeasure z₀ z₁)) A C f h‖≤
          (2*(G-g₀)*(Real.pi*(q^((j:ℝ)/2)/q^2)*M))*
          Real.sqrt (∫ x in tubeEnergyShell a b,‖f x‖^2)*
          Real.sqrt (∫ y in tubeEnergyShell c d,‖h y‖^2) := by
  have hg(g:TubeSignedGDomainDot g₀ G):tubeSignedGCoordDot g₀ G g≠0 :=
    abs_pos.mp (hg₀.trans_le (tubeSignedGCoord_abs_dot g hg₀).1)
  have hz(z:TubeEnergyInterval z₀ z₁):0<tubeBandZCoordDot z₀ z₁ z :=
    hz₀.trans_le z.property.1
  have hm(g:TubeSignedGDomainDot g₀ G):
      |η*tubeSignedGCoordDot g₀ G g|≤η*G:=by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (tubeSignedGCoord_abs_dot g hg₀).2 hη.le
  have hb0:0<shearB e:=by unfold shearB;positivity
  have h1(g:TubeSignedGDomainDot g₀ G):2*shearB e*|η*tubeSignedGCoordDot g₀ G g|≤1 :=
    (mul_le_mul_of_nonneg_left (hm g) (by positivity)).trans hsmall
  have h2(g:TubeSignedGDomainDot g₀ G):shearB e*(η*tubeSignedGCoordDot g₀ G g)^2<1:=by
    apply lt_of_le_of_lt _ hsmall2
    apply mul_le_mul_of_nonneg_left _ hb0.le
    rw [←sq_abs (η*tubeSignedGCoordDot g₀ G g)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm g) 2
  obtain ⟨A,C,hAC⟩:=tubeHighLiteralBandCoefficients_exist_dot
    (tubeSignedGCoordDot g₀ G) (tubeBandZCoordDot z₀ z₁)
    high e Q j hL hχ hζ hMid hD hE hR hq hη ha hc hg hz h1 h2 b d
  refine ⟨A,C,hAC,?_⟩
  intro f h hf hh
  exact tubeHighLiteralSignedAnnulusBand_bound_dot hg₀ hG hz₀ ha hc hb hd
    high e L Q j χ ζ FreqMid D E hR hq hη hsmall hsmall2 A C hAC hM hPacket f h hf hh

#print axioms tubeHighFrequency_ne_dot
#print axioms tubeHighDelta_slit_dot
#print axioms tubeHighDenominator_ne_dot
#print axioms tubeHighLiteralBandCoefficients_exist_dot
#print axioms tubeHighLiteralSignedAnnulusBand_actual_coeff_bound_dot
end Wigner.Opposing.Tube
