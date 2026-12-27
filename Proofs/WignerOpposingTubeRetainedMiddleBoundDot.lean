module
public import WignerOpposingTubeRetainedMiddlePairDot
public import WignerOpposingTubeActualEqualEnergyFixedGDot
public import OpposingEnergyPartition

@[expose] public section

/-! The actual middle-energy weak pair estimate at a fixed harmonic.
The temporal thresholds precede all cutoffs. In particular, this does
not replace the harmonic-dependent bound by its supremum over modes. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Complex
open scoped ContDiff ENNReal Topology ComplexConjugate
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
attribute [local instance] Measure.Subtype.measureSpace

theorem retained_middle_annulus_guards_dot
    {g₀ G l u e η : ℝ} (hg₀ : 0 < g₀) (hl : 0 < l) (hη : 0 < η)
    (hsmall : 2*shearB e*(η*G) ≤ 1)
    (hsmall2 : shearB e*(η*G)^2 < 1) :
    (∀ g : TubeSignedGDomainDot g₀ G, tubeSignedGCoordDot g₀ G g ≠ 0) ∧
    (∀ z : TubeEnergyInterval l u, 0 < tubeBandZCoordDot l u z) ∧
    (∀ g : TubeSignedGDomainDot g₀ G,
      2*shearB e*|η*tubeSignedGCoordDot g₀ G g| ≤ 1) ∧
    (∀ g : TubeSignedGDomainDot g₀ G,
      shearB e*(η*tubeSignedGCoordDot g₀ G g)^2 < 1) := by
  have hb : 0 ≤ shearB e := by unfold shearB; positivity
  have hs (g : TubeSignedGDomainDot g₀ G) :
      |η*tubeSignedGCoordDot g₀ G g| ≤ η*G := by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (tubeSignedGCoord_abs_dot g hg₀).2 hη.le
  refine ⟨fun g => abs_pos.mp (hg₀.trans_le (tubeSignedGCoord_abs_dot g hg₀).1),
    fun z => hl.trans_le z.property.1, ?_,?_⟩
  · intro g
    exact (mul_le_mul_of_nonneg_left (hs g) (by positivity)).trans hsmall
  · intro g
    have h : (η*tubeSignedGCoordDot g₀ G g)^2 ≤ (η*G)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs g) 2
    exact (mul_le_mul_of_nonneg_left h hb).trans_lt hsmall2

theorem retained_middle_regime_decay_nonneg_dot {q μ νmax rmax : ℝ}
    (hμ : 0 < μ) (k : ℕ) :
    0 ≤ tubeEqualEnergyRegimeDecay νmax rmax q μ k := by
  unfold tubeEqualEnergyRegimeDecay tubeEqualEnergySmallDecay
  split
  · positivity
  · split <;> positivity

/-- The signed-g mass, the physical prefactor and the fixed mode
operator norm combine before the dyadic sum. No angular multiplicity
or supremum occurs in this formula. -/
theorem retained_middle_mode_pair_bound_dot
    (high : Bool) {e L R q η G g₀ l u W a b c d M : ℝ}
    (hInter : high = false → q = 1) (he : 0 < e) (hL : 0 < L)
    (hR : 0 < R) (hq : 1 ≤ q) (hη : 0 < η) (hl : 0 < l)
    (hg₀ : 0 < g₀) (hG : g₀ ≤ G) (ha : 0 < a) (hc : 0 < c)
    (hbW : b < W^2) (hdW : d < W^2)
    (hdet : η*G ≤ q*l/4) (hsmall : 2*shearB e*(η*G) ≤ 1)
    (hsmall2 : shearB e*(η*G)^2 < 1) (hM : 0 ≤ M)
    (j k : ℕ) {χTube ζ χz χg : ℝ → ℝ} (hTube : ContDiff ℝ ∞ χTube)
    (hζ : LowPlateauDot ζ) (hz : ContDiff ℝ ∞ χz) (hg : ContDiff ℝ ∞ χg)
    (hgs : ∀ g, χg g ≠ 0 → g₀ ≤ |g| ∧ |g| ≤ G)
    {E : ℝ × ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
    (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b)
    (hPacket : ∀ g : TubeSignedGDomainDot g₀ G,
      ∀ f : C(TubeEnergyInterval a b, ℂ),
        (∫ U : TubeEnergyInterval c d,
          ‖∫ V : TubeEnergyInterval a b,
            retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g U V * f V
              ∂tubeEnergyMeasure a b‖^2 ∂tubeEnergyMeasure c d) ≤
          M^2*(∫ V, ‖f V‖^2 ∂tubeEnergyMeasure a b))
    {v f : ℝ → ℂ} (hv : Continuous v) (hf : Continuous f)
    (hvL : MemLp v 2 (volume : Measure ℝ)) (hfL : MemLp f 2 (volume : Measure ℝ)) :
    ‖retainedOriginalModePair e L j k χTube ζ χz χg E R q η l u W
      (fun x => conj (v x)) f‖ ≤
      (2*(G-g₀)*(Real.pi*(q^((j:ℝ)/2)/q^2)*M)) *
      (Real.sqrt (∫ x, ‖v x‖^2)*Real.sqrt (∫ x, ‖f x‖^2)) := by
  let νg := tubeSignedGMeasureDot g₀ G
  let νz := tubeEnergyMeasure l u
  let gc := tubeSignedGCoordDot g₀ G
  let zc := tubeBandZCoordDot l u
  let D := retainedPacketMap χz χg
  let χ : ℝ → ℂ := fun x => (χTube x : ℂ)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hTube
  have hD : ContDiff ℝ ∞ D := by
    exact (hz.comp contDiff_fst).mul (hg.comp contDiff_snd)
  obtain ⟨hgc,hzc,hs,hs2⟩ := retained_middle_annulus_guards_dot
    (g₀:=g₀) (l:=l) (u:=u) hg₀ hl hη hsmall hsmall2
  obtain ⟨A,C,hCoe⟩ := tubeHighLiteralBandCoefficients_exist_dot gc zc high e
    (l/4) j hL hχ hζ contDiff_const hD hE hR hq0 hη ha hc hgc hzc hs hs2 b d
  have hK := tubeHighSignedBandScalar_bound_dot νg νz gc zc high e L (l/4) j k
    χ ζ (fun _ => 1) D E hR hq0 hη ha hc hgc hzc hs hs2 A C hCoe hM hPacket
  rw [tubeSignedGMeasure_mass_dot hg₀ hG] at hK
  rw [retained_middle_mode_pair_kernel_eq_dot high hInter he hL hR hq hη hl
    hg₀ hG ha hc hbW hdW hdet hsmall hsmall2 j k hTube.continuous hζ
      hz.continuous hg.continuous hgs hE.continuous hES A C hCoe hv hf]
  let B := 2*(G-g₀)*(Real.pi*(q^((j:ℝ)/2)/q^2)*M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := angularParamScalarKernel (νg.prod νz) k
    (tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A)
    (tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C)
  have hP := tubeRadialSignedPair_bound_dot (tubeEnergyMeasure a b)
    (tubeEnergyMeasure c d) K hB hK (retainedMiddleTestDot f hf) (retainedMiddleTestDot v hv)
  have hf' := retained_middle_test_norm_le_dot (a:=a) (b:=b) hf hfL
  have hv' := retained_middle_test_norm_le_dot (a:=c) (b:=d) hv hvL
  calc
    _ ≤ B*tubeRadialTestNormDot (tubeEnergyMeasure a b) (retainedMiddleTestDot f hf)*
      tubeRadialTestNormDot (tubeEnergyMeasure c d) (retainedMiddleTestDot v hv) := hP
    _ ≤ B*Real.sqrt (∫ x, ‖f x‖^2)*Real.sqrt (∫ x, ‖v x‖^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf' hB) hv'
        (tubeRadialTestNorm_nonneg_dot _ _) (by positivity)
    _ = _ := by unfold B; ring

/-- Geometry-first retained middle receiver. The threshold depends
only on the fixed collars and coefficient region; the subsequently
chosen physical cutoffs and j affect J, not this threshold. -/
theorem retained_middle_mode_geometry_first_dot
    (high : Bool) {e a b c d l u r ηmax gmin G νmax rmax ε : ℝ}
    (he : 0 < e) (hr : 0 < r) (hza : 0 < l-r) (haa : 0 < a-r) (hca : 0 < c-r)
    (hηmax : 0 ≤ ηmax) (hgmin : 0 < gmin) (hG : gmin ≤ G)
    (hab : a ≤ b) (hcd : c ≤ d) (hz0 : l ≤ u) (hz2 : high = true → u ≤ 2)
    (hsmall : 2*shearB e*(ηmax*G) ≤ 1)
    (hsmall2 : shearB e*(ηmax*G)^2 < 1)
    (hνchart : νmax < gmin*min a c/4)
    (hνfield : νmax ≤ gmin*Real.sqrt (c-r)*Real.sqrt (a-r)/4)
    (hε : 0 < ε) (hνmax : νmax < gmin*ε/4) (hεa : 2*ε ≤ a) (hεc : 2*ε ≤ c)
    (hrmax : rmax*(G*Real.sqrt d*Real.sqrt b) ≤ 1/2) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧
      ∀ (j : ℕ) {L : ℝ} (hL : 0 < L) (hcap : 4*Real.sqrt (shearB e)*G ≤ L)
        {χTube : ℝ → ℝ} (hTube : ContDiff ℝ ∞ χTube)
        (hTubeS : tsupport χTube ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)))
        {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
        {χz χg : ℝ → ℝ} (hz : ContDiff ℝ ∞ χz) (hg : ContDiff ℝ ∞ χg)
        (hzS : tsupport χz ⊆ Icc l u)
        (hgS : ∀ g, χg g ≠ 0 → gmin ≤ |g| ∧ |g| ≤ G)
        {E : ℝ × ℝ → ℝ} (hE : ContDiff ℝ ∞ E)
        (hES : tsupport E ⊆ Ioo c d ×ˢ Ioo a b),
      ∃ J : ℝ, 0 ≤ J ∧
      ∀ {R q η W : ℝ}, 1 ≤ R → 1 ≤ q → q^2 ≤ R → 0 < η → η ≤ ηmax →
        (high = false → q = 1) → q*η ≤ H → η*G ≤ q*l/4 →
        b < W^2 → d < W^2 → ∀ k : ℕ, ∀ {v f : ℝ → ℂ},
          Continuous v → Continuous f → MemLp v 2 (volume : Measure ℝ) →
          MemLp f 2 (volume : Measure ℝ) →
          ‖retainedOriginalModePair e L j k χTube ζ χz χg E R q η l u W
            (fun x => conj (v x)) f‖ ≤
          (2*(G-gmin)*(Real.pi*(q^((j:ℝ)/2)/q^2)*
            (J*Real.sqrt q*tubeEqualEnergyRegimeDecay νmax rmax q (R*q^2*η) (k+1)))) *
            (Real.sqrt (∫ x, ‖v x‖^2)*Real.sqrt (∫ x, ‖f x‖^2)) := by
  have hG0 := hgmin.le.trans hG
  obtain ⟨H,hH,hH1,hB⟩ := tube_actual_equal_energy_fixedg_geometry_first high hr
    hza haa hca hηmax hgmin hG0 hab hcd hz0 hz2 hsmall hsmall2 hνchart hνfield
    hε hνmax hεa hεc hrmax
  refine ⟨H,hH,hH1,?_⟩
  intro j L hL hcap χTube hTube hTubeS ζ hζ χz χg hz hg hzS hgS E hE hES
  let χ : ℝ → ℂ := fun x => (χTube x : ℂ)
  let D := retainedPacketMap χz χg
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hTube
  have hχS : tsupport χ ⊆ Icc (-1/(16*shearB e)) (1/(16*shearB e)) := by
    have h : tsupport χ = tsupport χTube := by
      unfold tsupport
      congr 1
      ext x
      simp [χ,Function.support]
    rw [h]
    exact hTubeS
  have hD : ContDiff ℝ ∞ D := (hz.comp contDiff_fst).mul (hg.comp contDiff_snd)
  have hDS : tsupport D ⊆ Icc l u ×ˢ (univ : Set ℝ) := by
    refine closure_minimal ?_ (isClosed_Icc.prod isClosed_univ)
    intro p hp
    have ht : χz p.1 ≠ 0 := left_ne_zero_of_mul hp
    exact ⟨hzS (subset_closure ht),mem_univ _⟩
  obtain ⟨J,hJ,hP⟩ := hB (l/4) j hL hcap hχ hχS hζ contDiff_const hD hE hDS hES
  refine ⟨J,hJ,?_⟩
  intro R q η W hR hq hqR hη hηup hInter hsmallBand hdet hbW hdW k v f hv hf hvL hfL
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hμ : 0 < R*q^2*η := by positivity
  have hM : 0 ≤ J*Real.sqrt q*tubeEqualEnergyRegimeDecay νmax rmax q (R*q^2*η) (k+1) :=
    mul_nonneg (mul_nonneg hJ (Real.sqrt_nonneg _)) (retained_middle_regime_decay_nonneg_dot hμ _)
  have hsd : η*G ≤ ηmax*G := mul_le_mul_of_nonneg_right hηup hG0
  have hs : 2*shearB e*(η*G) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsd (by unfold shearB; positivity)).trans hsmall
  have hs2 : shearB e*(η*G)^2 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ η*G) hsd 2)
      (by unfold shearB; positivity)).trans_lt hsmall2
  apply retained_middle_mode_pair_bound_dot high hInter he hL hR0 hq hη
    (by linarith : 0 < l) hgmin hG (by linarith : 0 < a) (by linarith : 0 < c)
    hbW hdW hdet hs hs2 hM j k hTube hζ hz hg hgS hE hES ?_ hv hf hvL hfL
  intro g h
  exact hP hR hq hqR hη hηup (tubeSignedGCoord_abs_dot g hgmin).1
    (tubeSignedGCoord_abs_dot g hgmin).2 hInter hsmallBand k h

#print axioms retained_middle_annulus_guards_dot
#print axioms retained_middle_regime_decay_nonneg_dot
#print axioms retained_middle_mode_pair_bound_dot
#print axioms retained_middle_mode_geometry_first_dot
end Wigner.Opposing.Tube
