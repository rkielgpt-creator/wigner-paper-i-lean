module
public import WignerOpposingTubeRetainedPacketBridgeDot
public import WignerOpposingTubeActualBandCoeffContinuityDot

@[expose] public section

/-! The actual retained positive-energy panel as a signed radial weak
pair. The author's angular-mode normalization is kept, and the sharp
fixed-harmonic scalar estimate is used before any dyadic sum. -/
noncomputable section
namespace Wigner.Opposing.Tube

open MeasureTheory Set Complex
open scoped ContDiff Interval ENNReal Topology ComplexConjugate
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
attribute [local instance] Measure.Subtype.measureSpace

abbrev RetainedMiddleCoefficientDot (g₀ G l u : ℝ) :=
  C((TubeSignedGDomainDot g₀ G × TubeEnergyInterval l u) ×
      (ℝ × ℝ), ℂ)

def retainedMiddleTestDot {a b : ℝ} (f : ℝ → ℂ) (hf : Continuous f) :
    C(TubeEnergyInterval a b, ℂ) :=
  ⟨fun x => f x, hf.comp continuous_subtypeVal⟩

/-- The middle energy mask is literally zero outside its support,
including the original normalized angular packet. -/
theorem retained_middle_packet_zero_energy_dot (high : Bool)
    {e L l u R q η g U V : ℝ} (j k : ℕ)
    (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (hE : E (U,V) = 0) :
    retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g U V = 0 := by
  unfold retainedPacketDot tubeHighFixedGPacketValueDot
  have h (z θ : ℝ) : tubeNonstatBase high e L (l/4) j
      (fun x => (χTube x : ℂ)) ζ (fun _ => 1) (retainedPacketMap χz χg)
        E (1/R) q η g ((V,(z,U)),θ) = 0 := by
    unfold tubeNonstatBase
    split
    · exact tubeNonstatRaw_zero_E high e L (l/4) j
        (fun x => (χTube x : ℂ)) ζ (fun _ => 1) (retainedPacketMap χz χg)
        E (1/R) q η g ((V,(z,U)),θ) hE
    · rfl
  simp only [h,zero_mul,intervalIntegral.integral_zero,integral_zero,mul_zero]

/-- The true signed annulus; endpoints of the positive time chart do
not alter its Lebesgue mass. -/
theorem retained_middle_signed_restrict_dot {g₀ G : ℝ}
    (hg₀ : 0 < g₀) (hG : g₀ ≤ G) {F : ℝ → ℂ}
    (hOff : ∀ g, g ∉ tubeSignedGSetDot g₀ G → F g = 0) :
    (∫ g in Ioc (-G) G, F g) =
      ∫ g : TubeSignedGDomainDot g₀ G, F g ∂tubeSignedGMeasureDot g₀ G := by
  have hs : tubeSignedGSetDot g₀ G ⊆ Icc (-G) G := by
    intro g hg
    rcases hg with h | h
    · exact ⟨h.1, h.2.trans (by linarith)⟩
    · exact ⟨(by linarith : -G ≤ g₀).trans h.1, h.2⟩
  rw [← integral_Icc_eq_integral_Ioc, tubeSignedGMeasureDot,
    integral_subtype_comap (tubeSignedGSet_compact_dot g₀ G).measurableSet]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hs
    (fun g hg => hOff g hg.2)

/-- Restrict the original positive energy box to a compact positive
rectangle containing the literal middle multiplier. The only
integrability used for the product interchange follows from the
continuous radial kernel on this rectangle. -/
theorem retained_middle_box_pair_dot
    {a b c d W : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbW : b < W^2) (hdW : d < W^2)
    (Φ : ℝ × ℝ → ℂ)
    (hOff : ∀ p, p ∉ Icc c d ×ˢ Icc a b → Φ p = 0)
    (K : C(TubeEnergyInterval a b × TubeEnergyInterval c d, ℂ))
    (f : C(TubeEnergyInterval a b, ℂ)) (v : C(TubeEnergyInterval c d, ℂ))
    (hEq : ∀ (y : TubeEnergyInterval a b) (x : TubeEnergyInterval c d),
      Φ (x,y) = K (y,x)*f y*conj (v x)) :
    (∫ p, Φ p ∂retainedUVMeasure W) =
      tubeRadialSignedPairDot (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
        K f v := by
  let S := Icc c d ×ˢ Icc a b
  let J : ↥S → TubeEnergyInterval a b × TubeEnergyInterval c d :=
    fun p => (⟨p.1.2,p.property.2⟩,⟨p.1.1,p.property.1⟩)
  have hJ : Continuous J := by unfold J; fun_prop
  have hC : ContinuousOn Φ S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : S.domRestrict Φ =
        (fun p : ↥S => K (J p)*f (J p).1*conj (v (J p).2)) := by
      funext p
      exact hEq (J p).1 (J p).2
    rw [he]
    fun_prop
  have hI : Integrable Φ (((volume : Measure ℝ).restrict (Icc c d)).prod
      ((volume : Measure ℝ).restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hs : S ⊆ Ioo (0:ℝ) (W^2) ×ˢ Ioo (0:ℝ) (W^2) := by
    intro p hp
    exact ⟨⟨hc.trans_le hp.1.1,hp.1.2.trans_lt hdW⟩,
      ⟨ha.trans_le hp.2.1,hp.2.2.trans_lt hbW⟩⟩
  calc
    _ = ∫ p in S, Φ p ∂(volume.prod volume) := by
      unfold retainedUVMeasure
      rw [Measure.prod_restrict]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod measurableSet_Ioo) hs (fun p hp => hOff p hp.2)
    _ = ∫ x in Icc c d, ∫ y in Icc a b, Φ (x,y) := by
      unfold S
      rw [← Measure.prod_restrict]
      exact integral_prod _ hI
    _ = ∫ x : TubeEnergyInterval c d, ∫ y : TubeEnergyInterval a b,
          Φ (x,y) ∂tubeEnergyMeasure a b ∂tubeEnergyMeasure c d := by
      refine (integral_subtype_comap (μ:=volume) (measurableSet_Icc (a:=c) (b:=d))
        (fun x => ∫ y in Icc a b, Φ (x,y))).symm.trans ?_
      apply integral_congr_ae
      filter_upwards with x
      exact (integral_subtype_comap (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))
        (fun y => Φ (x,y))).symm
    _ = _ := by
      unfold tubeRadialSignedPairDot
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      exact hEq y x

/-- Exact individual signed-g radial kernel, including precisely one
pi from the probability-sphere harmonic normalization. -/
theorem retained_middle_fixedg_kernel_dot
    {g₀ G l u a b c d e L R q η : ℝ}
    (high : Bool) (j k : ℕ) (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (hR : 0 < R) (hq : 0 < q) (hη : 0 < η) (ha : 0 < a) (hc : 0 < c)
    (hg : ∀ g : TubeSignedGDomainDot g₀ G, tubeSignedGCoordDot g₀ G g ≠ 0)
    (hz : ∀ z : TubeEnergyInterval l u, 0 < tubeBandZCoordDot l u z)
    (hsmall : ∀ g : TubeSignedGDomainDot g₀ G,
      2*shearB e*|η*tubeSignedGCoordDot g₀ G g| ≤ 1)
    (hsmall2 : ∀ g : TubeSignedGDomainDot g₀ G,
      shearB e*(η*tubeSignedGCoordDot g₀ G g)^2 < 1)
    (A C : RetainedMiddleCoefficientDot g₀ G l u)
    (hCoeff : tubeHighLiteralBandCoefficientsDot (tubeSignedGCoordDot g₀ G)
      (tubeBandZCoordDot l u) high e L (l/4) j (fun x => (χTube x:ℂ))
      ζ (fun _ => 1) (retainedPacketMap χz χg) E R q η A C a b c d)
    (g : TubeSignedGDomainDot g₀ G) (y : TubeEnergyInterval a b)
    (x : TubeEnergyInterval c d) :
    tubeActualFixedGFamilyDot (tubeEnergyMeasure l u) k A C (g,(y,x)) =
      (Real.pi:ℂ)*retainedPacketPrefactorDot R q j*
      retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g x y*
      Complex.exp ((tubeHighRadialPhase (shearB e) R q η g x y:ℂ)*Complex.I) := by
  let J := tubeActualFixedGFamilyDot (a:=a) (b:=b) (c:=c) (d:=d)
    (tubeEnergyMeasure l u) k A C
  let gc := tubeSignedGCoordDot g₀ G
  let J₀ := tubeHighActualPhaseRemovedFamilyDot (shearB e) R q η j gc J
  have hJ := congrArg (fun K : C(TubeEnergyInterval a b × TubeEnergyInterval c d, ℂ) =>
      K (y,x)) (tubeHighActualPhaseRemoved_curry_dot (shearB e) hR hq η j gc J g)
  change J (g,(y,x)) =
    tubeHighBandOutsideDot R q j*tubeHighOutputRadialPhaseDot (shearB e) R q η (g:ℝ) x*
      tubeHighInputRadialPhaseDot (shearB e) R q η (g:ℝ) y*J₀ (g,(y,x)) at hJ
  have hP : J₀ (g,(y,x)) =
      retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g x y :=
    tubeHighActualNormalizedFixedG_packet_dot (tubeEnergyMeasure l u) gc
      (tubeBandZCoordDot l u) high e L (l/4) j k (fun z => (χTube z:ℂ))
      ζ (fun _ => 1) (retainedPacketMap χz χg) E hR hq hη ha hc hg hz
      hsmall hsmall2 A C hCoeff g y x
  have hRad : Complex.exp ((tubeHighRadialPhase (shearB e) R q η g x y:ℂ)*Complex.I) =
      tubeHighOutputRadialPhaseDot (shearB e) R q η (g:ℝ) x *
      tubeHighInputRadialPhaseDot (shearB e) R q η (g:ℝ) y :=
    (tube_high_radial_phases_unit (shearB e) R q η (g:ℝ) (x:ℝ) (y:ℝ)).1
  have hOutside : tubeHighBandOutsideDot R q j =
      (Real.pi:ℂ)*retainedPacketPrefactorDot R q j := by
    unfold tubeHighBandOutsideDot retainedPacketPrefactorDot
    simp only [div_eq_mul_inv,mul_assoc]
  change J (g,(y,x)) = _
  rw [hJ,hP,hOutside,hRad]
  ring

/-- The original retained mode and the already defined signed
harmonic scalar kernel are precisely the same weak pair on any
rectangle strictly containing the middle support. -/
theorem retained_middle_mode_pair_kernel_eq_dot
    (high : Bool) {e L R q η G g₀ l u W a b c d : ℝ}
    (hInter : high = false → q = 1) (he : 0 < e) (hL : 0 < L)
    (hR : 0 < R) (hq : 1 ≤ q) (hη : 0 < η) (hl : 0 < l)
    (hg₀ : 0 < g₀) (hG : g₀ ≤ G) (ha : 0 < a) (hc : 0 < c)
    (hbW : b < W^2) (hdW : d < W^2)
    (hdet : η*G ≤ q*l/4) (hsmall : 2*shearB e*(η*G) ≤ 1)
    (hsmall2 : shearB e*(η*G)^2 < 1)
    (j k : ℕ) {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube)
    (hζ : LowPlateauDot ζ) (hz : Continuous χz) (hg : Continuous χg)
    (hgs : ∀ g, χg g ≠ 0 → g₀ ≤ |g| ∧ |g| ≤ G)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b)
    (A C : RetainedMiddleCoefficientDot g₀ G l u)
    (hCoeff : tubeHighLiteralBandCoefficientsDot (tubeSignedGCoordDot g₀ G)
      (tubeBandZCoordDot l u) high e L (l/4) j (fun x => (χTube x:ℂ))
      ζ (fun _ => 1) (retainedPacketMap χz χg) E R q η A C a b c d)
    {v f : ℝ → ℂ} (hv : Continuous v) (hf : Continuous f) :
    retainedOriginalModePair e L j k χTube ζ χz χg E R q η l u W
      (fun x => conj (v x)) f =
    tubeRadialSignedPairDot (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
      (angularParamScalarKernel ((tubeSignedGMeasureDot g₀ G).prod
        (tubeEnergyMeasure l u)) k
        (tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A)
        (tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C))
      (retainedMiddleTestDot f hf) (retainedMiddleTestDot v hv) := by
  let νg := tubeSignedGMeasureDot g₀ G
  let νz := tubeEnergyMeasure l u
  let μ := tubeEnergyMeasure a b
  let ν := tubeEnergyMeasure c d
  let f₀ : C(TubeEnergyInterval a b,ℂ) := retainedMiddleTestDot f hf
  let v₀ : C(TubeEnergyInterval c d,ℂ) := retainedMiddleTestDot v hv
  let J := tubeActualFixedGFamilyDot (a:=a) (b:=b) (c:=c) (d:=d) νz k A C
  let Φ (g : ℝ) (p : ℝ×ℝ) :=
    (Real.pi:ℂ)*(retainedPacketPrefactorDot R q j*
      retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g p.1 p.2*
      Complex.exp ((tubeHighRadialPhase (shearB e) R q η g p.1 p.2:ℂ)*Complex.I)*
      (conj (v p.1)*f p.2))
  have hG0 : 0 ≤ G := hg₀.le.trans hG
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hgc : ∀ g : TubeSignedGDomainDot g₀ G, tubeSignedGCoordDot g₀ G g ≠ 0 :=
    fun g => abs_pos.mp (hg₀.trans_le (tubeSignedGCoord_abs_dot g hg₀).1)
  have hzc : ∀ z : TubeEnergyInterval l u, 0 < tubeBandZCoordDot l u z :=
    fun z => hl.trans_le z.property.1
  have hs1 (g : TubeSignedGDomainDot g₀ G) :
      2*shearB e*|η*tubeSignedGCoordDot g₀ G g| ≤ 1 := by
    have h : |η*tubeSignedGCoordDot g₀ G g| ≤ η*G := by
      rw [abs_mul,abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (tubeSignedGCoord_abs_dot g hg₀).2 hη.le
    exact (mul_le_mul_of_nonneg_left h (by unfold shearB; positivity)).trans hsmall
  have hs2 (g : TubeSignedGDomainDot g₀ G) :
      shearB e*(η*tubeSignedGCoordDot g₀ G g)^2 < 1 := by
    have h : |η*tubeSignedGCoordDot g₀ G g| ≤ η*G := by
      rw [abs_mul,abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (tubeSignedGCoord_abs_dot g hg₀).2 hη.le
    have h' : (η*tubeSignedGCoordDot g₀ G g)^2 ≤ (η*G)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact (mul_le_mul_of_nonneg_left h' (by unfold shearB; positivity)).trans_lt hsmall2
  have hGoff (g : ℝ) (h : G < |g|) : χg g = 0 := by
    by_contra hn
    exact (not_lt_of_ge (hgs g hn).2) h
  have hGzero (g : ℝ) (h : g ∉ tubeSignedGSetDot g₀ G) : χg g = 0 := by
    by_contra hn
    obtain ⟨h1,h2⟩ := hgs g hn
    apply h
    by_cases hp : 0 ≤ g
    · rw [abs_of_nonneg hp] at h1 h2
      exact Or.inr ⟨h1,h2⟩
    · rw [abs_of_neg (lt_of_not_ge hp)] at h1 h2
      exact Or.inl ⟨by linarith,by linarith⟩
  have hOff (g : ℝ) (p : ℝ×ℝ) (hp : p ∉ Icc c d ×ˢ Icc a b) : Φ g p = 0 := by
    have hE0 : E p = 0 := by
      by_contra hn
      have hh : p ∈ tsupport E := subset_closure hn
      exact hp (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hES hh))
    simp only [Φ,retained_middle_packet_zero_energy_dot high j k χTube ζ χz χg E hE0,
      mul_zero,zero_mul]
  have hPair (g : TubeSignedGDomainDot g₀ G) :
      (∫ p, Φ g p ∂retainedUVMeasure W) =
        tubeRadialSignedPairDot μ ν (J.curry g) f₀ v₀ := by
    apply retained_middle_box_pair_dot ha hc hbW hdW (Φ g) (hOff g)
    intro y x
    have hh := retained_middle_fixedg_kernel_dot high j k χTube ζ χz χg E
      hR hq0 hη ha hc hgc hzc hs1 hs2 A C hCoeff g y x
    change Φ g (x,y) = J (g,(y,x))*f y*conj (v x)
    have hh' : J (g,(y,x)) = _ := hh
    rw [hh']
    unfold Φ
    ring
  calc
    _ = ∫ g in Ioc (-G) G, ∫ p, Φ g p ∂retainedUVMeasure W := by
      rw [retained_mode_pair_fixedg_dot (f:=fun x => conj (v x)) high hInter he hL hR hq hη hl hG0 hdet
        hsmall2 j k hTube hζ hz hg hGoff hE (Complex.continuous_conj.comp hv) hf]
      simp only [Φ,integral_const_mul]
    _ = ∫ g : TubeSignedGDomainDot g₀ G, ∫ p, Φ g p ∂retainedUVMeasure W ∂νg := by
      apply retained_middle_signed_restrict_dot hg₀ hG
      intro g h
      simp only [Φ,retained_packet_zero_g_dot high j k χTube ζ χz χg E (hGzero g h),
        zero_mul,mul_zero,integral_zero]
    _ = ∫ g, tubeRadialSignedPairDot μ ν (J.curry g) f₀ v₀ ∂νg := by
      apply integral_congr_ae
      filter_upwards with g
      exact hPair g
    _ = _ := by
      rw [← tubeSignedRadialPair_fubini_dot νg μ ν J f₀ v₀]
      unfold J νg νz μ ν f₀ v₀
      rw [← tubeActualSignedAngularKernel_eq_dot]

/-- Restricting a continuous L² test to a compact energy interval never
increases its full radial norm. -/
theorem retained_middle_test_norm_le_dot {a b : ℝ}
    {f : ℝ → ℂ} (hf : Continuous f) (hL : MemLp f 2 (volume : Measure ℝ)) :
    tubeRadialTestNormDot (tubeEnergyMeasure a b) (retainedMiddleTestDot f hf) ≤
      Real.sqrt (∫ x, ‖f x‖^2) := by
  unfold tubeRadialTestNormDot retainedMiddleTestDot
  refine (congrArg Real.sqrt (integral_subtype_comap (μ:=volume)
    (measurableSet_Icc (a:=a) (b:=b)) (fun x => ‖f x‖^2))).le.trans ?_
  exact Real.sqrt_le_sqrt (setIntegral_le_integral
    ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL)
    (ae_of_all _ (fun x => sq_nonneg ‖f x‖)))

#print axioms retained_middle_packet_zero_energy_dot
#print axioms retained_middle_signed_restrict_dot
#print axioms retained_middle_box_pair_dot
#print axioms retained_middle_fixedg_kernel_dot
#print axioms retained_middle_mode_pair_kernel_eq_dot
#print axioms retained_middle_test_norm_le_dot
end Wigner.Opposing.Tube
