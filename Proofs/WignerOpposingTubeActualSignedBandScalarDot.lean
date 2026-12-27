module
public import WignerOpposingTubeActualRadialPhasePulloutDot

@[expose] public section

/-! # Actual signed-g band scalar projection and physical shell norm

The signed g integral is retained in the scalar harmonic kernel.
At each fixed g the two true radial phases are removed by unitary
multiplication. The physical kernel identity is proved using the
literal SOURCE050 density and the native probability angular and
physical Cartesian shell pairing. The remaining scalar input is
only the per-g oscillatory z,θ Packet norm from Lemma 6.2 and its
angular branches; no full physical operator estimate is assumed. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff Interval Topology ENNReal

section CompactBand
variable {G Z : Type*}
  [MetricSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [MetricSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]
variable {a b c d : ℝ}

/-- Integrate the actual harmonic factor in z at each signed g;
the kernel still depends continuously on both energy variables. -/
def tubeActualFixedGFamilyDot (νz:Measure Z) (l:ℕ)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ)) :
    C(G×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ) :=
  let H:=angularParamScalarFamily l
    (tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A)
    (tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C)
  let F:C(Z×(G×(TubeEnergyInterval a b×TubeEnergyInterval c d)),ℂ):=
    ⟨fun p=>H ((p.2.1,p.1),p.2.2),H.continuous.comp (by fun_prop)⟩
  tubeSignedRadialKernelDot νz F

theorem tubeActualFixedGFamily_apply_dot (νz:Measure Z) [IsFiniteMeasure νz]
    (l:ℕ) (A C:C((G×Z)×(ℝ×ℝ),ℂ))
    (g:G) (v:TubeEnergyInterval a b) (u:TubeEnergyInterval c d) :
    tubeActualFixedGFamilyDot νz l A C (g,(v,u)) =
      ∫ z,tubePhysicalRadialK A ((g,z),(v,u)) *
        angularExponentialEigenvalue l (tubePhysicalRadialW C ((g,z),(v,u))) ∂νz := by
  unfold tubeActualFixedGFamilyDot
  rw [tubeSignedRadialKernel_apply_dot]
  rfl

theorem tubeActualSignedAngularKernel_eq_dot (νg:Measure G) [IsFiniteMeasure νg]
    (νz:Measure Z) [IsFiniteMeasure νz] (l:ℕ)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ)) :
    angularParamScalarKernel (νg.prod νz) l
      (tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A)
      (tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C) =
        tubeSignedRadialKernelDot νg (tubeActualFixedGFamilyDot νz l A C) := by
  ext p
  obtain ⟨v,u⟩:=p
  rw [angularParamScalarKernel_apply,tubeSignedRadialKernel_apply_dot]
  let F:=fun t:G×Z=>tubePhysicalRadialK A (t,(v,u)) *
    angularExponentialEigenvalue l (tubePhysicalRadialW C (t,(v,u)))
  have hF:Continuous F:=
    ((tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A).continuous.comp (by fun_prop)).mul
      ((angularExponentialEigenvalue_continuous l).comp
        ((tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C).continuous.comp (by fun_prop)))
  have hI : Integrable F (νg.prod νz) :=hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ t,F t ∂νg.prod νz)=_
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with g
  exact (tubeActualFixedGFamily_apply_dot νz l A C g v u).symm

theorem tubeHighBandOutside_ne_dot {R q:ℝ} (hR:0<R) (hq:0<q) (j:ℕ):
    tubeHighBandOutsideDot R q j≠0:=by
  intro h
  have hp:=tubeHighBandOutside_norm_dot hR hq j
  rw [h,norm_zero] at hp
  have hpos:0<Real.pi*(q^((j:ℝ)/2)/q^2):=by positivity
  linarith

theorem tubeHighBandOutside_mul_lambda_dot {R q:ℝ} (hR:0<R) (hq:0<q) (j:ℕ):
    tubeHighBandOutsideDot R q j*((R*q:ℝ):ℂ) =
      (Real.pi:ℂ)*tubeHighBandPrefactor R q j := by
  unfold tubeHighBandOutsideDot
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hR hq).ne')

/-- The actual continuous normalized fixed-g kernel is obtained by
removing the scalar and the two unitary radial factors from the
integrated genuine harmonic projection. This definition does not
presume any continuity theorem for an oscillatory approximation. -/
def tubeHighActualPhaseRemovedFamilyDot (β R q η:ℝ) (j:ℕ) (γ:C(G,ℝ))
    (J:C(G×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ)) :
    C(G×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ):=
  ⟨fun p=>(tubeHighBandOutsideDot R q j)⁻¹*
      conj (Complex.exp (((-(R*q^2)*tubeBandBetaInf β (η*γ p.1)*(p.2.1:ℝ):ℝ):ℂ)*Complex.I)) *
      conj (Complex.exp (((-(R*q^2)*tubeBandAlphaInf β (η*γ p.1)*(p.2.2:ℝ):ℝ):ℂ)*Complex.I)) *
      J p,by
      unfold tubeBandBetaInf tubeBandAlphaInf
      fun_prop⟩

theorem tubeHighActualPhaseRemovedFamily_apply_dot (β R q η:ℝ) (j:ℕ)
    (γ:C(G,ℝ)) (J:C(G×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ))
    (g:G) (v:TubeEnergyInterval a b) (u:TubeEnergyInterval c d):
    tubeHighActualPhaseRemovedFamilyDot β R q η j γ J (g,(v,u)) =
      (tubeHighBandOutsideDot R q j)⁻¹*
      conj (tubeHighInputRadialPhaseDot β R q η (γ g) v) *
      conj (tubeHighOutputRadialPhaseDot β R q η (γ g) u)*J (g,(v,u)) := rfl

theorem tubeHighActualPhaseRemoved_curry_dot (β : ℝ) {R q:ℝ}
    (hR:0<R) (hq:0<q) (η:ℝ) (j:ℕ) (γ:C(G,ℝ))
    (J:C(G×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ)) (g:G):
    J.curry g =
      tubeRadialUnitaryKernelDot (tubeHighBandOutsideDot R q j)
        (tubeHighInputRadialPhaseDot β R q η (γ g))
        (tubeHighOutputRadialPhaseDot β R q η (γ g))
        ((tubeHighActualPhaseRemovedFamilyDot β R q η j γ J).curry g) := by
  ext p
  obtain ⟨v,u⟩:=p
  let c₀:=tubeHighBandOutsideDot R q j
  let i₀:=tubeHighInputRadialPhaseDot β R q η (γ g) v
  let o₀:=tubeHighOutputRadialPhaseDot β R q η (γ g) u
  have hi:i₀*conj i₀=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show ‖i₀‖=1 from tubeHighInputRadialPhase_norm_dot β R q η (γ g) v]
    norm_num
  have ho:o₀*conj o₀=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show ‖o₀‖=1 from tubeHighOutputRadialPhase_norm_dot β R q η (γ g) u]
    norm_num
  have hc:c₀≠0 := tubeHighBandOutside_ne_dot hR hq j
  change J (g,(v,u))=c₀*o₀*i₀*
    tubeHighActualPhaseRemovedFamilyDot β R q η j γ J (g,(v,u))
  rw [tubeHighActualPhaseRemovedFamily_apply_dot]
  change _=c₀*o₀*i₀*(c₀⁻¹*conj i₀*conj o₀*J (g,(v,u)))
  calc
    _ = (c₀*c₀⁻¹)*(i₀*conj i₀)*(o₀*conj o₀)*J (g,(v,u)) := by
      rw [mul_inv_cancel₀ hc,hi,ho,one_mul,one_mul,one_mul]
    _ = _ := by ring

/-- The exact λ-normalized oscillatory Packet at one signed g.
Input V is the first energy index, output U is the second.
The phase is the literal SOURCE050 normalized phase, Fourier
degree n=l+1, and the base is the actual positive zero extension. -/
def tubeHighFixedGPacketValueDot (νz:Measure Z) (zcoord:C(Z,ℝ))
    (high:Bool) (e L Q:ℝ) (j l:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ)
    (R q η g V U:ℝ):ℂ :=
  ((R*q:ℝ):ℂ) *
    ∫ z,(∫ θ in 0..2*Real.pi,
      tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η g
        ((V,(zcoord z,U)),θ) *
      Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g (zcoord z) U V θ-
        ((l+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)) ∂νz

/-- Exact physical A,C formula on the retained positive rectangles;
the maps are not arbitrary replacements for the actual Gaussian. -/
def tubeHighLiteralBandCoefficientsDot
    (gcoord:C(G,ℝ)) (zcoord:C(Z,ℝ))
    (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (R q η:ℝ)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ))
    (a b c d:ℝ) : Prop :=
  ∀ g:G,∀ z:Z,∀ v:TubeEnergyInterval a b,∀ u:TubeEnergyInterval c d,
    A ((g,z),((v:ℝ),(u:ℝ))) =
      tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E
        R q η (gcoord g) (zcoord z)
        (tubeNonstatPhysicalTime e q η (gcoord g) (zcoord z)) (u:ℝ) (v:ℝ) ∧
    C ((g,z),((v:ℝ),(u:ℝ))) =
      tubeHighCartesianBandCross e R q (zcoord z)
        (tubeNonstatPhysicalTime e q η (gcoord g) (zcoord z))

/-- The continuous actual phase-removed kernel has exactly the
literal Packet value. The θ integral and the z integral are not
bounded or separated here; the signed g pairing is still pending. -/
theorem tubeHighActualNormalizedFixedG_packet_dot
    (νz:Measure Z) [IsFiniteMeasure νz] (gcoord:C(G,ℝ)) (zcoord:C(Z,ℝ))
    (high:Bool) (e L Q:ℝ) (j l:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {R q η:ℝ}
    (hR:0<R) (hq:0<q) (hη:0<η) (ha:0<a) (hc:0<c)
    (hg:∀g:G,gcoord g≠0) (hz:∀z:Z,0<zcoord z)
    (hsmall:∀g:G,2*shearB e*|η*gcoord g|≤1)
    (hsmall2:∀g:G,shearB e*(η*gcoord g)^2<1)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ))
    (hCoeff:tubeHighLiteralBandCoefficientsDot gcoord zcoord high e L Q j χ ζ FreqMid D E
      R q η A C a b c d)
    (g:G) (v:TubeEnergyInterval a b) (u:TubeEnergyInterval c d):
    tubeHighActualPhaseRemovedFamilyDot (shearB e) R q η j gcoord
      (tubeActualFixedGFamilyDot νz l A C) (g,(v,u)) =
      tubeHighFixedGPacketValueDot νz zcoord high e L Q j l χ ζ FreqMid D E R q η
        (gcoord g) v u := by
  let β:=shearB e
  let V:ℝ:=v
  let U:ℝ:=u
  let γ:=gcoord g
  let c₀:=tubeHighBandOutsideDot R q j
  let i₀:=tubeHighInputRadialPhaseDot β R q η γ v
  let o₀:=tubeHighOutputRadialPhaseDot β R q η γ u
  let P:=tubeHighFixedGPacketValueDot νz zcoord high e L Q j l χ ζ FreqMid D E R q η γ V U
  have hV:0<V:=ha.trans_le v.property.1
  have hU:0<U:=hc.trans_le u.property.1
  have hi:i₀*conj i₀=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show ‖i₀‖=1 from tubeHighInputRadialPhase_norm_dot β R q η γ v]
    norm_num
  have ho:o₀*conj o₀=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show ‖o₀‖=1 from tubeHighOutputRadialPhase_norm_dot β R q η γ u]
    norm_num
  have hc₀:c₀≠0:=tubeHighBandOutside_ne_dot hR hq j
  have «hRλ» := tubeHighBandOutside_mul_lambda_dot hR hq j
  let B:=fun z:Z=>fun θ:ℝ=>
    tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η γ ((V,(zcoord z,U)),θ)*
       Complex.exp ((((R*q)*tubeHighOscPhase β q η γ (zcoord z) U V θ-
          ((l+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)
  have hJ:tubeActualFixedGFamilyDot νz l A C (g,(v,u))=c₀*o₀*i₀*P:=by
    rw [tubeActualFixedGFamily_apply_dot]
    calc
      _ = ∫ z,(Real.pi:ℂ)*tubeHighBandPrefactor R q j*
          (o₀*i₀)*(∫ θ in 0..2*Real.pi,B z θ) ∂νz := by
        apply integral_congr_ae
        filter_upwards with z
        let t:=tubeNonstatPhysicalTime e q η γ (zcoord z)
        have hPos:((V,(zcoord z,U)),(0:ℝ))∈tubeNonstatPositive:=⟨hz z,hU,hV⟩
        have hDet:=tubeNonstatPhysicalDetune_exact
          (by positivity : 0<1/R) hq hη (hg g) (hsmall g) (hsmall2 g) hPos
        have ht:0<t:=hDet.1
        have hγ:gamma β (q*zcoord z) t=η*γ:=hDet.2.1
        have hs:0<1-β*(η*γ)^2:=sub_pos.mpr (hsmall2 g)
        obtain ⟨hA,hC⟩:=hCoeff g z v u
        have hD:=tubeHighPhysicalRadialDensity_exact_dot high e L Q j l hR hq (hz z) ht hη
          hU hV hγ hs χ ζ FreqMid D E
        have hBase (θ:ℝ):
          tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/R) q η γ ((V,(zcoord z,U)),θ)=
            tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
              (1/R) q η γ (tubeFreeEnergyAngle (zcoord z) U V θ) := by
          have hh:((V,(zcoord z,U)),θ)∈tubeNonstatPositive:=⟨hz z,hU,hV⟩
          simp only [tubeNonstatBase,hh,if_true,tubeNonstatRaw]
          rfl
        have hRad:Complex.exp ((tubeHighRadialPhase β R q η γ U V:ℂ)*Complex.I)=o₀*i₀:=
          (tube_high_radial_phases_unit β R q η γ U V).1
        unfold tubePhysicalRadialK tubePhysicalRadialW
        change ((Real.pi^2*Real.sqrt U*Real.sqrt V:ℝ):ℂ)*A ((g,z),(V,U))*
          angularExponentialEigenvalue l (C ((g,z),(V,U))*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ))=_
        rw [hA,hC]
        push_cast
        rw [show tubeHighCartesianBandCross e R q (zcoord z) t*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)=
          tubeHighCartesianBandCross e R q (zcoord z) t*(Real.sqrt V:ℂ)*(Real.sqrt U:ℂ) by ring]
        dsimp only [B]
        simp_rw [hBase]
        rw [hRad] at hD
        exact hD
      _ = ((Real.pi:ℂ)*tubeHighBandPrefactor R q j*(o₀*i₀))*
          (∫ z,(∫ θ in 0..2*Real.pi,B z θ) ∂νz) := by rw [integral_const_mul]
      _ = _ := by
        unfold P tubeHighFixedGPacketValueDot
        change _=c₀*o₀*i₀*(((R*q:ℝ):ℂ)*(∫ z,(∫ θ in 0..2*Real.pi,B z θ) ∂νz))
        rw [show (Real.pi:ℂ)*tubeHighBandPrefactor R q j = c₀*((R*q:ℝ):ℂ) from «hRλ».symm]
        ring
  rw [tubeHighActualPhaseRemovedFamily_apply_dot,hJ]
  change c₀⁻¹*conj i₀*conj o₀*(c₀*o₀*i₀*P)=P
  calc
    _=(c₀*c₀⁻¹)*(i₀*conj i₀)*(o₀*conj o₀)*P:=by ring
    _=_:=by rw [mul_inv_cancel₀ hc₀,hi,ho,one_mul,one_mul,one_mul]

/-- Actual fixed-g normalized Packet estimate, then true signed g
integration, yields the native scalar harmonic kernel norm. -/
theorem tubeHighSignedBandScalar_bound_dot
    (νg:Measure G) [IsFiniteMeasure νg] (νz:Measure Z) [IsFiniteMeasure νz]
    (gcoord:C(G,ℝ)) (zcoord:C(Z,ℝ))
    (high:Bool) (e L Q:ℝ) (j l:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {R q η:ℝ}
    (hR:0<R) (hq:0<q) (hη:0<η) (ha:0<a) (hc:0<c)
    (hg:∀g:G,gcoord g≠0) (hz:∀z:Z,0<zcoord z)
    (hsmall:∀g:G,2*shearB e*|η*gcoord g|≤1)
    (hsmall2:∀g:G,shearB e*(η*gcoord g)^2<1)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ))
    (hCoeff:tubeHighLiteralBandCoefficientsDot gcoord zcoord high e L Q j χ ζ FreqMid D E
      R q η A C a b c d)
    {M:ℝ} (hM:0≤M)
    (hPacket:∀ g:G,∀ f:C(TubeEnergyInterval a b,ℂ),
      (∫ u:TubeEnergyInterval c d,
        ‖∫ v:TubeEnergyInterval a b,
          tubeHighFixedGPacketValueDot νz zcoord high e L Q j l χ ζ FreqMid D E
            R q η (gcoord g) v u * f v ∂tubeEnergyMeasure a b‖^2 ∂tubeEnergyMeasure c d) ≤
        M^2*(∫ v,‖f v‖^2 ∂tubeEnergyMeasure a b)) :
    radialScalarEstimate (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
      (angularParamScalarKernel (νg.prod νz) l (tubePhysicalRadialK A) (tubePhysicalRadialW C))
      ((νg Set.univ).toReal*(Real.pi*(q^((j:ℝ)/2)/q^2)*M)) := by
  let J:=tubeActualFixedGFamilyDot (a:=a) (b:=b) (c:=c) (d:=d) νz l A C
  let K:=tubeHighActualPhaseRemovedFamilyDot (shearB e) R q η j gcoord J
  have hK (g:G):radialScalarEstimate (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
      (K.curry g) M := by
    intro f
    simp_rw [radialVectorKernel_apply]
    have he(v:TubeEnergyInterval a b)(u:TubeEnergyInterval c d):
        K.curry g (v,u)=tubeHighFixedGPacketValueDot νz zcoord high e L Q j l χ ζ FreqMid D E
          R q η (gcoord g) v u :=
      tubeHighActualNormalizedFixedG_packet_dot νz gcoord zcoord high e L Q j l χ ζ FreqMid D E
        hR hq hη ha hc hg hz hsmall hsmall2 A C hCoeff g v u
    simp_rw [he,smul_eq_mul]
    exact hPacket g f
  have hfix(g:G):radialScalarEstimate (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
      (J.curry g) (‖tubeHighBandOutsideDot R q j‖*M) := by
    rw [tubeHighActualPhaseRemoved_curry_dot (shearB e) hR hq η j gcoord J g]
    exact tubeHighFixedGUnitary_bound_dot (shearB e) R q η (gcoord g) j (K.curry g) (hK g)
  have hsum:=tubeSignedRadialKernel_bound_dot νg (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
    J (mul_nonneg (norm_nonneg _) hM) hfix
  rw [tubeHighBandOutside_norm_dot hR hq] at hsum
  rw [tubeActualSignedAngularKernel_eq_dot νg νz l A C]
  exact hsum

/-- End-to-end actual physical Cartesian shell scalar norm at this
one band, uniform in the degree with no angular multiplicity
summation. This is not the later dyadic band summation. -/
theorem tubeHighSignedPhysicalBand_bound_dot
    (νg:Measure G) [IsFiniteMeasure νg] (νz:Measure Z) [IsFiniteMeasure νz]
    (gcoord:C(G,ℝ)) (zcoord:C(Z,ℝ))
    (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {R q η:ℝ}
    (hR:0<R) (hq:0<q) (hη:0<η) (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (hg:∀g:G,gcoord g≠0) (hz:∀z:Z,0<zcoord z)
    (hsmall:∀g:G,2*shearB e*|η*gcoord g|≤1)
    (hsmall2:∀g:G,shearB e*(η*gcoord g)^2<1)
    (A C:C((G×Z)×(ℝ×ℝ),ℂ))
    (hCoeff:tubeHighLiteralBandCoefficientsDot gcoord zcoord high e L Q j χ ζ FreqMid D E
      R q η A C a b c d)
    {M:ℝ} (hM:0≤M)
    (hPacket:∀ l:ℕ,∀ g:G,∀ f:C(TubeEnergyInterval a b,ℂ),
      (∫ u:TubeEnergyInterval c d,
        ‖∫ v:TubeEnergyInterval a b,
          tubeHighFixedGPacketValueDot νz zcoord high e L Q j l χ ζ FreqMid D E
            R q η (gcoord g) v u * f v ∂tubeEnergyMeasure a b‖^2 ∂tubeEnergyMeasure c d) ≤
        M^2*(∫ v,‖f v‖^2 ∂tubeEnergyMeasure a b))
    (f h:TubeE4→ℂ) (hf:Continuous f) (hh:Continuous h) :
    ‖tubePhysicalBandPair (a:=a) (b:=b) (c:=c) (d:=d) (νg.prod νz) A C f h‖≤
      ((νg Set.univ).toReal*(Real.pi*(q^((j:ℝ)/2)/q^2)*M))*
      Real.sqrt (∫ x in tubeEnergyShell a b,‖f x‖^2)*
      Real.sqrt (∫ y in tubeEnergyShell c d,‖h y‖^2) := by
  apply tube_physical_band_scalar_to_full ha hc hb hd (νg.prod νz) A C (by positivity) _ f h hf hh
  intro l
  exact tubeHighSignedBandScalar_bound_dot νg νz gcoord zcoord high e L Q j l χ ζ FreqMid D E
    hR hq hη ha hc hg hz hsmall hsmall2 A C hCoeff hM (hPacket l)

end CompactBand

section LiteralSignedInterval

/-- The signed dyadic g annulus used in the actual band, with both
negative and positive pieces retained. This is not a replacement by
|g| or by a one-sided parameter. -/
def tubeSignedGSetDot (g₀ G:ℝ) : Set ℝ :=
  Icc (-G) (-g₀) ∪ Icc g₀ G

abbrev TubeSignedGDomainDot (g₀ G:ℝ) := tubeSignedGSetDot g₀ G

theorem tubeSignedGSet_compact_dot (g₀ G:ℝ):
    IsCompact (tubeSignedGSetDot g₀ G) :=
  isCompact_Icc.union isCompact_Icc

instance tubeSignedGDomain_compact_dot (g₀ G:ℝ):CompactSpace (TubeSignedGDomainDot g₀ G) :=
  isCompact_iff_compactSpace.mp (tubeSignedGSet_compact_dot g₀ G)

def tubeSignedGMeasureDot (g₀ G:ℝ):Measure (TubeSignedGDomainDot g₀ G) :=
  (volume:Measure ℝ).comap Subtype.val

instance tubeSignedGMeasure_finite_dot (g₀ G:ℝ):IsFiniteMeasure (tubeSignedGMeasureDot g₀ G):=by
  constructor
  unfold tubeSignedGMeasureDot
  have hm:MeasurableSet (tubeSignedGSetDot g₀ G):=
    measurableSet_Icc.union measurableSet_Icc
  rw [(MeasurableEmbedding.subtypeVal hm).comap_apply,image_univ,Subtype.range_val]
  exact (tubeSignedGSet_compact_dot g₀ G).measure_ne_top.lt_top

theorem tubeSignedGMeasure_mass_dot {g₀ G:ℝ} (hg₀:0<g₀) (hG:g₀≤G):
    (tubeSignedGMeasureDot g₀ G Set.univ).toReal=2*(G-g₀):=by
  have hm:MeasurableSet (tubeSignedGSetDot g₀ G):=
    measurableSet_Icc.union measurableSet_Icc
  have hDis:Disjoint (Icc (-G) (-g₀)) (Icc g₀ G):=by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2,hy.1]
  have hD:0≤G-g₀:=sub_nonneg.mpr hG
  unfold tubeSignedGMeasureDot
  rw [(MeasurableEmbedding.subtypeVal hm).comap_apply,image_univ,Subtype.range_val]
  unfold tubeSignedGSetDot
  rw [measure_union hDis measurableSet_Icc,Real.volume_Icc,Real.volume_Icc,
    show (-g₀)-(-G)=G-g₀ by ring,←ENNReal.ofReal_add hD hD,
    ENNReal.toReal_ofReal (add_nonneg hD hD)]
  ring

def tubeSignedGCoordDot (g₀ G:ℝ):C(TubeSignedGDomainDot g₀ G,ℝ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def tubeBandZCoordDot (z₀ z₁:ℝ):C(TubeEnergyInterval z₀ z₁,ℝ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem tubeSignedGCoord_abs_dot {g₀ G:ℝ} (g:TubeSignedGDomainDot g₀ G)
    (hg₀:0<g₀) :
    g₀≤|tubeSignedGCoordDot g₀ G g| ∧ |tubeSignedGCoordDot g₀ G g|≤G := by
  change g₀≤|(g:ℝ)| ∧ |(g:ℝ)|≤G
  rcases g.property with hn|hp
  · rw [abs_of_nonpos (le_trans hn.2 (by linarith))]
    exact ⟨by linarith [hn.2],by linarith [hn.1]⟩
  · rw [abs_of_pos (hg₀.trans_le hp.1)]
    exact hp

/-- The concrete signed annulus × z interval form of the physical
band bound. The prefactor is π P and the only final signed parameter
cost is the **actual** mass 2(G−g₀). All θ and z oscillation stays
in the fixed-g Packet. -/
theorem tubeHighLiteralSignedAnnulusBand_bound_dot
    {g₀ G z₀ z₁ a b c d:ℝ}
    (hg₀:0<g₀) (hG:g₀≤G) (hz₀:0<z₀)
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {R q η:ℝ}
    (hR:0<R) (hq:0<q) (hη:0<η)
    (hsmall:2*shearB e*(η*G)≤1)
    (hsmall2:shearB e*(η*G)^2<1)
    (A C:C((TubeSignedGDomainDot g₀ G×TubeEnergyInterval z₀ z₁)×(ℝ×ℝ),ℂ))
    (hCoeff:tubeHighLiteralBandCoefficientsDot (tubeSignedGCoordDot g₀ G)
      (tubeBandZCoordDot z₀ z₁) high e L Q j χ ζ FreqMid D E
      R q η A C a b c d)
    {M:ℝ} (hM:0≤M)
    (hPacket:∀ l:ℕ,∀ g:TubeSignedGDomainDot g₀ G,
      ∀ f:C(TubeEnergyInterval a b,ℂ),
      (∫ u:TubeEnergyInterval c d,
        ‖∫ v:TubeEnergyInterval a b,
          tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
            high e L Q j l χ ζ FreqMid D E R q η (g:ℝ) v u * f v ∂tubeEnergyMeasure a b‖^2
          ∂tubeEnergyMeasure c d) ≤
        M^2*(∫ v,‖f v‖^2 ∂tubeEnergyMeasure a b))
    (f h:TubeE4→ℂ) (hf:Continuous f) (hh:Continuous h) :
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
  have hB:0<shearB e:=by unfold shearB;positivity
  have h1(g:TubeSignedGDomainDot g₀ G):2*shearB e*|η*tubeSignedGCoordDot g₀ G g|≤1:=
    (mul_le_mul_of_nonneg_left (hm g) (by positivity)).trans hsmall
  have h2(g:TubeSignedGDomainDot g₀ G):shearB e*(η*tubeSignedGCoordDot g₀ G g)^2<1:=by
    apply lt_of_le_of_lt _ hsmall2
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm g) 2
  have H:=tubeHighSignedPhysicalBand_bound_dot (tubeSignedGMeasureDot g₀ G)
    (tubeEnergyMeasure z₀ z₁) (tubeSignedGCoordDot g₀ G) (tubeBandZCoordDot z₀ z₁)
    high e L Q j χ ζ FreqMid D E hR hq hη ha hc hb hd hg hz h1 h2 A C hCoeff hM hPacket f h hf hh
  rw [tubeSignedGMeasure_mass_dot hg₀ hG] at H
  exact H

end LiteralSignedInterval

#print axioms tubeSignedGSet_compact_dot
#print axioms tubeSignedGMeasure_mass_dot
#print axioms tubeSignedGCoord_abs_dot
#print axioms tubeHighLiteralSignedAnnulusBand_bound_dot

#print axioms tubeActualFixedGFamily_apply_dot
#print axioms tubeActualSignedAngularKernel_eq_dot
#print axioms tubeHighBandOutside_ne_dot
#print axioms tubeHighBandOutside_mul_lambda_dot
#print axioms tubeHighActualPhaseRemovedFamily_apply_dot
#print axioms tubeHighActualPhaseRemoved_curry_dot
#print axioms tubeHighActualNormalizedFixedG_packet_dot
#print axioms tubeHighSignedBandScalar_bound_dot
#print axioms tubeHighSignedPhysicalBand_bound_dot
end Wigner.Opposing.Tube
end
