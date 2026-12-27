module
public import WignerOpposingTubeActualSignedBandScalarDot
public import OpposingRetainedPhysical

@[expose] public section

/-! Thin bridge to the author's checked retained angular-mode chart.
There is no second time Jacobian, Cartesian dilation or angular
normalization here. The author's panel has the common pi outside
(retained_original_mode_pair_eq). The packet has lambda inside. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real MeasureTheory Complex
open scoped ContDiff Topology Interval ENNReal
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
attribute [local instance] Measure.Subtype.measureSpace

def retainedPacketMap (χz χg : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => χz p.1 * χg p.2

/-- The extra high-frequency gate is identically one on the entire
author band, including q=1. The actual band cutoff is in chi_z. -/
theorem retained_packet_frequency_gate_dot {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    {q z l : ℝ} (hq : 1 ≤ q) (hl : 0 < l) (hz : l ≤ z) :
    1 - ζ (q*z/(l/4)) = 1 := by
  have hz0 := hl.trans_le hz
  have hqz : l ≤ q*z := hz.trans (le_mul_of_one_le_left hz0.le hq)
  have h4 : 4 ≤ q*z/(l/4) := by
    apply (le_div_iff₀ (by positivity : 0 < l/4)).2
    linarith
  have hpos : 0 ≤ q*z/(l/4) := by positivity
  rw [hζ.zero _ (by rw [abs_of_nonneg hpos]; linarith),sub_zero]

def retainedPacketDot (high : Bool) (e L l u : ℝ) (j k : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (R q η g U V : ℝ) : ℂ :=
  tubeHighFixedGPacketValueDot (tubeEnergyMeasure l u) (tubeBandZCoordDot l u)
    high e L (l/4) j k (fun x => (χTube x : ℂ)) ζ (fun _ => 1)
    (retainedPacketMap χz χg) E R q η g V U

def retainedPacketPrefactorDot (R q : ℝ) (j : ℕ) : ℂ :=
  tubeHighBandPrefactor R q j / ((R*q : ℝ) : ℂ)

theorem retained_packet_prefactor_mul_dot {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (j : ℕ) :
    retainedPacketPrefactorDot R q j * ((R*q : ℝ) : ℂ) =
      tubeHighBandPrefactor R q j := by
  unfold retainedPacketPrefactorDot
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hR hq).ne')

theorem retained_packet_prefactor_norm_dot {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    (j : ℕ) :
    ‖retainedPacketPrefactorDot R q j‖ = q^((j:ℝ)/2)/q^2 := by
  rw [retainedPacketPrefactorDot,norm_div,tube_high_band_prefactor_norm hR hq,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hR hq)]
  field_simp [hR.ne',hq.ne']

/-- The exact scalar which was integrated in the native author panel.
The two tests have the native order (output U, input V). -/
theorem retained_packet_integrand_dot (high : Bool) {e L R q η g l z U V : ℝ}
    (hInter : high = false → q = 1)
    (hL : 0 < L) (hR : 0 < R) (hq : 1 ≤ q) (hη : 0 < η)
    (hl : 0 < l) (hz : l ≤ z) (hU : 0 < U) (hV : 0 < V)
    (hdet : |η*g| ≤ q*z/4) (hsmall : shearB e*(η*g)^2 < 1)
    (j k : ℕ) (χTube : ℝ → ℝ) {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    (χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (f v : ℝ → ℂ) (θ : ℝ) :
    retainedBandValue e L j χTube ζ χz χg (retainedEnergyRoot E)
      q R η (↑(k+1:ℕ)) f v (θ,g,z,(U,V)) =
    tubeHighBandPrefactor R q j *
      (tubeNonstatBase high e L (l/4) j (fun x => (χTube x : ℂ)) ζ
        (fun _ => 1) (retainedPacketMap χz χg) E (1/R) q η g ((V,(z,U)),θ) *
      Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ -
        ((k+1:ℕ):ℝ)*θ : ℝ) : ℂ)*Complex.I)) *
      Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V : ℂ)*Complex.I) *
      (f U*v V) := by
  let b := shearB e
  let σ := 1/R
  let t := angularT b (q*z) (η*g)
  let p := tubePhysicalChartPoint σ q η g z U V θ
  let X := polarX (Real.sqrt U)
  let Y := polarY (Real.sqrt V) θ
  let x := fun i : Fin 4 => q*Real.sqrt R*X i
  let y := fun i : Fin 4 => q*Real.sqrt R*Y i
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hq0 := zero_lt_one.trans_le hq
  have hz0 := hl.trans_le hz
  have hσ : 0 < σ := by unfold σ; positivity
  have hRad := (separatedT_lower_dot hb (mul_pos hq0 hz0) le_rfl hdet).2.2
  have ht : 0 < t := by unfold t angularT; positivity
  have hγ : gamma b (q*z) t = η*g :=
    separated_gamma_angularT_dot hb0.ne' (mul_ne_zero hq0.ne' hz0.ne') hRad.le
  have hmask := tubeActualHighMask_exact high e (Q:=l/4) (U:=U) (V:=V) (θ:=θ)
    hL (by positivity) hσ hq0 hη hz0 ht hInter hγ p
    (by simp [p,tubePhysicalChartPoint_eq]) (by simp [p,tubePhysicalChartPoint_eq])
    (by simp [p,tubePhysicalChartPoint_eq]) (by simp [p,tubePhysicalChartPoint_eq])
    (by simp [p,tubePhysicalChartPoint_eq]) (by simp [p,tubePhysicalChartPoint_eq])
    (by simp [p,tubePhysicalChartPoint_eq]) (by simp [p,tubePhysicalChartPoint_eq])
    (by simp [p,tubePhysicalChartPoint_eq]) (by simp [p,tubePhysicalChartPoint_eq])
    ζ (fun _ => 1) (retainedPacketMap χz χg) E (fun _ => 1)
  have hmask' : tubeActualHighMask high e L (l/4) ζ (fun _ => 1)
      (retainedPacketMap χz χg) E (fun _ => 1) p =
      (((1-ζ ((q*z)/σ))*(1-ζ ((t-center b (q*z))/(L*σ))) *
        (χz z*χg g)*E (U,V) : ℝ) : ℂ) := by
    cases high <;> simpa only [b,ite_true,ite_false,ite_self,retained_packet_frequency_gate_dot hζ hq hl hz,
      retainedPacketMap,mul_one] using hmask
  have hbase : tubeNonstatBase high e L (l/4) j (fun x => (χTube x : ℂ))
      ζ (fun _ => 1) (retainedPacketMap χz χg) E σ q η g ((V,(z,U)),θ) =
      tubeFixedDressedAmplitude high e L (l/4) j (fun x => (χTube x : ℂ)) ζ
        (fun _ => 1) (retainedPacketMap χz χg) E (fun _ => 1) σ q η g
        (tubeFreeEnergyAngle z U V θ) := by
    have hp : (((V,(z,U)),θ) : TubeNonstatFreeCoord × ℝ) ∈ tubeNonstatPositive :=
      ⟨hz0,hU,hV⟩
    simp only [tubeNonstatBase,hp,ite_true,tubeNonstatRaw]
    rfl
  have hsc := tube_high_physical_integrand_exact high e L (l/4) j (k+1) (θ:=θ)
      hR hq0 hz0 ht hη hU.le hV.le hγ (by linarith)
      (fun x => (χTube x : ℂ)) ζ (fun _ => 1)
      (retainedPacketMap χz χg) E (fun _ => 1)
  dsimp only at hsc
  change tubeWeight e σ (q*z) t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*((R*q^2:ℝ):ℂ)*
      ((η:ℂ)/coeffC b (frequency σ (q*z)) t) *
      (χTube (t-center b (q*z)):ℂ) *
      tubeActualHighMask high e L (l/4) ζ (fun _ => 1)
        (retainedPacketMap χz χg) E (fun _ => 1) p *
      Complex.exp (exponent b (frequency σ (q*z)) t x y) *
      Complex.exp (((-((k+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I) = _ at hsc
  rw [hmask',← hbase] at hsc
  have hUV := tube_high_polar_scale_exact hR.le hU.le hV.le q θ
  dsimp only at hUV
  have hExp : separatedOriginalPhysicalGaussianDot b σ q z η g (↑(k+1:ℕ)) θ U V =
      Complex.exp (exponent b (frequency σ (q*z)) t x y) *
        Complex.exp (((-((k+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I) := by
    unfold separatedOriginalPhysicalGaussianDot exponent
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    change _ = -coeffA b (frequency σ (q*z)) t*(squareNorm x:ℂ) -
      coeffB b (frequency σ (q*z)) t*(squareNorm y:ℂ) +
      coeffC b (frequency σ (q*z)) t*(scalarProd x y:ℂ) + _
    rw [show squareNorm x = R*q^2*U from hUV.1,
      show squareNorm y = R*q^2*V from hUV.2.1,
      show scalarProd x y = R*q^2*Real.sqrt U*Real.sqrt V*Real.cos θ from hUV.2.2]
    dsimp only [σ,t]
    push_cast
    field_simp [hR.ne']
    ring
  have hroot : retainedEnergyRoot E
      (separatedPhysicalEnergyPointDot q R η (σ/η) g θ (z,U,V)) = E (U,V) := by
    change E ((Real.sqrt U)^2,(Real.sqrt V)^2) = E (U,V)
    rw [Real.sq_sqrt hU.le,Real.sq_sqrt hV.le]
  have hR' : 1/σ = R := by unfold σ; simp
  unfold retainedBandValue separatedOriginalPhysicalIntegrandDot
  dsimp only
  change (separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg
      (retainedEnergyRoot E) (separatedPhysicalEnergyPointDot q R η (σ/η) g θ (z,U,V)):ℂ) *
    separatedPhysicalBandScalarDot e σ q z t η j *
    separatedOriginalPhysicalGaussianDot b σ q z η g (↑(k+1:ℕ)) θ U V * (f U*v V) = _
  rw [hExp]
  unfold separatedOriginalPhysicalCutoffDot separatedPhysicalBandScalarDot
  rw [hroot,hR',separatedHigh_gaussianPrefactor_dot]
  have hK : q^2/σ = R*q^2 := by rw [div_eq_mul_inv,← one_div,hR']; ring
  rw [hK]
  calc
    _ = (tubeWeight e σ (q*z) t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ (q*z))^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*((R*q^2:ℝ):ℂ)*
      ((η:ℂ)/coeffC b (frequency σ (q*z)) t) *
      (χTube (t-center b (q*z)):ℂ) *
      (((1-ζ ((q*z)/σ))*(1-ζ ((t-center b (q*z))/(L*σ))) *
        (χz z*χg g)*E (U,V) : ℝ):ℂ) *
      Complex.exp (exponent b (frequency σ (q*z)) t x y) *
      Complex.exp (((-((k+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)) * (f U*v V) := by
        dsimp only [t]
        push_cast
        ring
    _ = _ := by rw [hsc]; ring

/-- Integration in z and theta only. The radial phase and the scalar
outside lambda are independent of z,theta. The signed g remains fixed. -/
theorem retained_fixedg_mode_eq_dot (high : Bool) {e L R q η g l u U V : ℝ}
    (hInter : high = false → q = 1)
    (hL : 0 < L) (hR : 0 < R) (hq : 1 ≤ q) (hη : 0 < η)
    (hl : 0 < l) (hU : 0 < U) (hV : 0 < V)
    (hdet : |η*g| ≤ q*l/4) (hsmall : shearB e*(η*g)^2 < 1)
    (j k : ℕ) (χTube : ℝ → ℝ) {ζ : ℝ → ℝ} (hζ : LowPlateauDot ζ)
    (χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (f v : ℝ → ℂ) :
    (∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),
      retainedBandValue e L j χTube ζ χz χg (retainedEnergyRoot E)
        q R η (↑(k+1:ℕ)) f v (θ,g,z,(U,V))) =
    retainedPacketPrefactorDot R q j * retainedPacketDot high e L l u j k χTube ζ χz χg E
      R q η g U V *
      Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V:ℂ)*Complex.I) *
      (f U*v V) := by
  let B (z θ : ℝ) := tubeNonstatBase high e L (l/4) j (fun x => (χTube x : ℂ)) ζ
    (fun _ => 1) (retainedPacketMap χz χg) E (1/R) q η g ((V,(z,U)),θ) *
    Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ -
      ((k+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)
  let P := Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V:ℂ)*Complex.I)
  have hI : (∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),
      retainedBandValue e L j χTube ζ χz χg (retainedEnergyRoot E)
        q R η (↑(k+1:ℕ)) f v (θ,g,z,(U,V))) =
      ∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),
        tubeHighBandPrefactor R q j * B z θ * P * (f U*v V) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    apply setIntegral_congr_fun measurableSet_Icc
    intro θ _
    exact retained_packet_integrand_dot high hInter hL hR hq hη hl hz.1 hU hV
      (hdet.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz.1
        ((zero_lt_one.trans_le hq).le)) (by norm_num))) hsmall
      j k χTube hζ χz χg E f v θ
  rw [hI]
  simp_rw [integral_mul_const,integral_const_mul]
  have hPkt : retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g U V =
      ((R*q:ℝ):ℂ) * (∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi),B z θ) := by
    unfold retainedPacketDot tubeHighFixedGPacketValueDot
    simp_rw [intervalIntegral.integral_of_le (show 0 ≤ 2*Real.pi by positivity),
      ← integral_Icc_eq_integral_Ioc]
    congr 1
    exact integral_subtype_comap (μ:=volume) (measurableSet_Icc (a:=l) (b:=u))
      (fun z => ∫ θ in Icc (0:ℝ) (2*Real.pi), B z θ)
  rw [hPkt]
  simp only [← mul_assoc,retained_packet_prefactor_mul_dot hR (zero_lt_one.trans_le hq)]
  ring

/-- The same true finite product measure as the author, grouped by
g, then energy, then z and theta. No uniform absolute bound is used. -/
theorem retained_fixedg_fubini_dot {F : RetainedBandPoint → ℂ} {G l u W : ℝ}
    (h : Integrable F (retainedBandMeasure G l u W)) :
    (∫ x, F x ∂retainedBandMeasure G l u W) =
      ∫ g in Ioc (-G) G, ∫ p,
        (∫ z in Icc l u, ∫ θ in Icc (0:ℝ) (2*Real.pi), F (θ,g,z,p))
          ∂retainedUVMeasure W := by
  let μθ := (volume : Measure ℝ).restrict (Icc 0 (2*Real.pi))
  let μg := (volume : Measure ℝ).restrict (Ioc (-G) G)
  let μz := (volume : Measure ℝ).restrict (Icc l u)
  let μp := retainedUVMeasure W
  let : SFinite μθ := by unfold μθ; infer_instance
  let : SFinite μg := by unfold μg; infer_instance
  let : SFinite μz := by unfold μz; infer_instance
  let : SFinite μp := by unfold μp retainedUVMeasure; infer_instance
  let A (x : ℝ × ℝ × ℝ × ℝ) := ∫ θ, F (θ,x) ∂μθ
  change Integrable F (μθ.prod (μg.prod (μz.prod μp))) at h
  have hA : Integrable A (μg.prod (μz.prod μp)) := h.integral_prod_right
  change (∫ x, F x ∂μθ.prod (μg.prod (μz.prod μp))) =
    ∫ g, ∫ p, (∫ z, A (g,z,p) ∂μz) ∂μp ∂μg
  rw [integral_prod_symm F h]
  change (∫ x, A x ∂μg.prod (μz.prod μp)) = _
  rw [integral_prod _ hA]
  apply integral_congr_ae
  filter_upwards [hA.prod_right_ae] with g hg
  exact integral_prod_symm _ hg


/-- Outside the actual signed-annulus support the packet vanishes
identically. This is not a bound assumed near the degenerate g=0. -/
theorem retained_packet_zero_g_dot (high : Bool) {e L l u R q η g U V : ℝ}
    (j k : ℕ) (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (hg : χg g = 0) :
    retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g U V = 0 := by
  unfold retainedPacketDot tubeHighFixedGPacketValueDot
  have hb (z θ : ℝ) : tubeNonstatBase high e L (l/4) j
      (fun x => (χTube x : ℂ)) ζ (fun _ => 1) (retainedPacketMap χz χg) E
      (1/R) q η g ((V,(z,U)),θ) = 0 := by
    unfold tubeNonstatBase
    split
    · exact tubeNonstatRaw_zero_D high e L (l/4) j (fun x => (χTube x : ℂ)) ζ
        (fun _ => 1) (retainedPacketMap χz χg) E (1/R) q η g ((V,(z,U)),θ)
        (by simp [retainedPacketMap,hg])
    · rfl
  simp only [hb,zero_mul,intervalIntegral.integral_zero,integral_zero,mul_zero]

/-- Original mode pair in the actual author normalization, with a
single pi. The harmonic index is fixed before any signed g integral. -/
theorem retained_mode_pair_fixedg_dot (high : Bool) {e L R q η G l u W : ℝ}
    (hInter : high = false → q = 1)
    (he : 0 < e) (hL : 0 < L) (hR : 0 < R) (hq : 1 ≤ q) (hη : 0 < η)
    (hl : 0 < l) (hG : 0 ≤ G) (hsmall : η*G ≤ q*l/4)
    (hsmall2 : shearB e*(η*G)^2 < 1)
    (j k : ℕ) {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube)
    (hζ : LowPlateauDot ζ) (hz : Continuous χz) (hg : Continuous χg)
    (hgs : ∀ g, G < |g| → χg g = 0)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) {f v : ℝ → ℂ}
    (hf : Continuous f) (hv : Continuous v) :
    retainedOriginalModePair e L j k χTube ζ χz χg E R q η l u W f v =
      (Real.pi:ℂ) * ∫ g in Ioc (-G) G, ∫ p,
        retainedPacketPrefactorDot R q j *
          retainedPacketDot high e L l u j k χTube ζ χz χg E R q η g p.1 p.2 *
          Complex.exp ((tubeHighRadialPhase (shearB e) R q η g p.1 p.2:ℂ)*Complex.I) *
          (f p.1*v p.2) ∂retainedUVMeasure W := by
  have hq0 := zero_lt_one.trans_le hq
  have hi := retainedBand_integrable (L:=L) (u:=u) (W:=W) j (↑(k+1:ℕ))
    he hq0 hR hη hl hsmall hTube hζ.smooth.continuous hz hg
      (show Continuous (retainedEnergyRoot E) from
        hE.comp (by fun_prop : Continuous (fun p : SeparatedAmplitudeChartDot => ((p 8)^2,(p 9)^2))))
      hf hv
  rw [retained_original_mode_pair_eq j k he hq0 hR hη hl hsmall hTube
    hζ.smooth.continuous hz hg hgs hE hf hv,retainedEnergy_panel_pair_eq,retainedBand_pair_eq hi,
    retained_fixedg_fubini_dot hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro g hgG
  have hηg : |η*g| ≤ η*G := by
    rw [abs_mul,abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (Ioc_subset_Icc_self hgG)) hη.le
  have hs : shearB e*(η*g)^2 < 1 := by
    have hsq : (η*g)^2 ≤ (η*G)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hηg 2
    exact (mul_le_mul_of_nonneg_left hsq (by unfold shearB; positivity)).trans_lt hsmall2
  unfold retainedUVMeasure
  rw [Measure.prod_restrict]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro p hp
  exact retained_fixedg_mode_eq_dot high hInter hL hR hq hη hl hp.1.1 hp.2.1
    (hηg.trans hsmall) hs j k χTube hζ χz χg E f v

#print axioms retained_packet_frequency_gate_dot
#print axioms retained_packet_prefactor_mul_dot
#print axioms retained_packet_prefactor_norm_dot
#print axioms retained_packet_integrand_dot
#print axioms retained_fixedg_mode_eq_dot
#print axioms retained_fixedg_fubini_dot
#print axioms retained_packet_zero_g_dot
#print axioms retained_mode_pair_fixedg_dot
end Wigner.Opposing.Tube
