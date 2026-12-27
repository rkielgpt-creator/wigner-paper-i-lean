module
public import WignerOpposingTubeExteriorTimeDot
public import WignerOpposingTubeNonstatPhysicalDetuneDot

@[expose] public section

/-! Pure-z derivatives of the actual high/intermediate normalized
Gaussian on unbounded spatial energies. Only the normalized scalar
parameters are compact. No q^n factor is taken from the joint
spatial-coordinate jet bound. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real Filter Metric
open scoped ContDiff Topology BigOperators
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)

def tubeExteriorDampingConstant (b z₁:ℝ):ℝ:=
  4+2*(3+2*b*z₁)^2+8*b*(1+z₁)^2

/-- High damping on any fixed positive time collar. This also covers
q=1 on the intermediate interval which may extend beyond z=2. -/
theorem tube_exterior_physical_decay_dot {b R q z z₁ t:ℝ}
    (hb:1≤b) (hR:1≤R) (hq:1≤q) (hz:0<z) (hz₁:z≤z₁)
    (ht:|t-center b (q*z)|≤1/(16*b)) (X Y:Fin 4→ℝ):
    (highResidualExponent b q X Y
      (((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z))).re≤
        -(1/tubeExteriorDampingConstant b z₁)*highEnergy q X Y:=by
  have hb0:=zero_lt_one.trans_le hb
  have hR0:=zero_lt_one.trans_le hR
  have hq0:=zero_lt_one.trans_le hq
  have hz₁':0<z₁:=hz.trans_le hz₁
  have hτ:0<q*z:=by positivity
  have ht0:0<t:=(tube_square_error hb hτ.le ht).1
  have hσ:0<1/R:=by positivity
  have hσ1:1/R≤1:=(div_le_one hR0).2 hR
  have hwidth:1/(16*b)≤1:=by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hcenter : center b (q*z) ≤ 2+2*b*(q*z) := by
    have hsq : b*(q*z)^2 ≤ (b*(q*z))^2 := by
      rw [mul_pow b (q*z)]; exact mul_le_mul_of_nonneg_right (show b ≤ b^2 by nlinarith only [hb, sq_nonneg (b-1)]) (sq_nonneg _)
    have hs : Real.sqrt (1+b*(q*z)^2) ≤ 1+b*(q*z) :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hsq,mul_nonneg hb0.le hτ.le]⟩
    unfold center; linarith only [hs]
  have htbound:|t|≤(3+2*b*z₁)*q:=by
    rw [abs_of_pos ht0]
    have ht' := (abs_le.mp (ht.trans hwidth)).2
    have h1:=mul_le_mul_of_nonneg_left hz₁ (show 0≤2*b*q by positivity)
    nlinarith only [ht',hcenter,h1,hq]
  let r:=Real.sqrt ((1/R)^2+(q*z)^2)
  have hr:0<r:=by unfold r; positivity
  have hrbd:r≤(1+z₁)*q:=by
    have hsq:(1/R)^2+(q*z)^2≤(1/R+q*z)^2:=by
      nlinarith only [mul_nonneg hσ.le hτ.le]
    have hroot:=Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩
    have h1:=mul_le_mul_of_nonneg_left hz₁ hq0.le
    exact hroot.trans (by nlinarith only [hσ1,hq,h1])
  have hco:=high_damping_coercive hb0 hq0 hr
    (show 0≤3+2*b*z₁ by positivity) (show 0<1+z₁ by positivity) htbound hrbd X Y
  have hco':highEnergy q X Y≤tubeExteriorDampingConstant b z₁*
      (-(exponent b (frequency (1/R) (q*z)) t
        (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re):=by
    unfold highEnergy highScaledP tubeExteriorDampingConstant
    rw [squareNorm_scale,high_damping_exact hb0 hR0]
    exact hco
  have hL:0<tubeExteriorDampingConstant b z₁:=by unfold tubeExteriorDampingConstant; positivity
  have hres:=high_residual_exponent_exact hb0 hR0 hq0 hz ht0 X Y
  obtain ⟨ha,hc,hg⟩:=undamped_coefficients hb0.ne' hτ.ne' t
  have hzero:(exponent b (frequency 0 (q*z)) t
      (fun i=>q*Real.sqrt R*X i) (fun i=>q*Real.sqrt R*Y i)).re=0:=by
    unfold exponent
    rw [ha,hc,hg]
    simp [Complex.mul_re]
  dsimp only at hres
  rw [hres,Complex.sub_re,hzero,sub_zero]
  have h:= (div_le_iff₀ hL).2 (hco'.trans_eq (mul_comm _ _))
  linarith only [h,show highEnergy q X Y/tubeExteriorDampingConstant b z₁=
    (1/tubeExteriorDampingConstant b z₁)*highEnergy q X Y by ring]

/-- The compact chart point for scalar differentiation, with dummy
positive energies. Actual spatial X,Y occur only in constant weights. -/
def tubeExteriorScalarPointDot (R q η g z:ℝ):TubeHighJointCoord:=
  tubePhysicalChartPoint (1/R) q η g z 1 1 0

theorem tube_exterior_scalar_point_mem_dot {R q η g z ηmax gmin G z₀ z₁:ℝ}
    (hR:1≤R) (hq:1≤q) (hRet:q^2≤R) (hη:0<η) (hηm:η≤ηmax)
    (hRη:1≤R*η) (hg:gmin≤|g|) (hgG:|g|≤G)
    (hz₀:0<z₀) (hz:z∈Icc z₀ z₁):
    tubeExteriorScalarPointDot R q η g z∈
      tubeHighChartCompact (1+ηmax+G+z₁) ηmax gmin G z₀ 1:=by
  have hR0:=zero_lt_one.trans_le hR
  have hq0:=zero_lt_one.trans_le hq
  have hz':0<z:=hz₀.trans_le hz.1
  have hηmax:0≤ηmax:=hη.le.trans hηm
  have hG:0≤G:=(abs_nonneg g).trans hgG
  have hz₁':0≤z₁:=hz'.le.trans hz.2
  have hqR:q≤R:=(by nlinarith [sq_nonneg (q-1)] : q≤q^2).trans hRet
  have hσ1:1/R≤1:=(div_le_one hR0).2 hR
  have h0:1/R/q≤1:=(div_le_one hq0).2 (hσ1.trans hq)
  have h1:1/R*q≤1:=by
    rw [show 1/R*q=q/R by ring]
    exact (div_le_one hR0).2 hqR
  have h2:1/q≤1:=(div_le_one hq0).2 hq
  have h3:1/R/η≤1:=by
    apply (div_le_one hη).2
    apply (div_le_iff₀ hR0).2
    simpa only [mul_comm] using hRη
  unfold tubeExteriorScalarPointDot tubeHighChartCompact
  rw [tubePhysicalChartPoint_eq]
  refine ⟨?_,by simpa using (show 0≤1/R/q by positivity),
    by simpa using (show 0≤1/R*q by positivity),by simpa using (show 0≤1/q by positivity),
    by simpa using hη.le,by simpa using hηm,by simpa using hg,by simpa using hgG,
    by simpa using hz.1,by norm_num,by norm_num⟩
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (show 0≤1+ηmax+G+z₁ by positivity)).2
  intro i
  simp only [one_div] at h0 h1 h2 h3
  fin_cases i <;> simp [Real.norm_eq_abs,abs_of_pos hR0,abs_of_pos hq0,abs_of_pos hη,abs_of_pos hz'] <;>
      linarith only [h0,h1,h2,h3,hηm,hgG,hz.2,hηmax,hG,hz₁']

def tubeExteriorFrozenScalarDot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D:ℝ×ℝ→ℝ):TubeHighJointCoord→ℂ:=
  highDressedScalar e j χ tubeHighChartP tubeHighChartZ
    (tubeActualHighMask high e L Q ζ FreqMid D (fun _=>1) (fun _=>1))

def tubeExteriorFrozenGaussianDot (b q:ℝ) (X Y:Fin 4→ℝ):TubeHighJointCoord→ℂ:=
  fun p=>Complex.exp (highResidualExponent b q X Y (tubeHighChartP p))

def tubeExteriorFrozenAmpDot (high:Bool) (e L Q:ℝ) (j:ℕ)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D:ℝ×ℝ→ℝ) (q:ℝ) (X Y:Fin 4→ℝ):
      TubeHighJointCoord→ℂ:=
  fun p=>tubeExteriorFrozenScalarDot high e L Q j χ ζ FreqMid D p*
    tubeExteriorFrozenGaussianDot (shearB e) q X Y p

theorem tube_exterior_frozen_scalar_smooth_dot (high:Bool) (e Q:ℝ) (j:ℕ)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D):
    ContDiffOn ℝ ∞ (tubeExteriorFrozenScalarDot high e L Q j χ ζ FreqMid D)
      (tubeHighChartOpen e):=by
  unfold tubeExteriorFrozenScalarDot
  exact highDressedScalar_smooth e j hχ tubeHighChartP_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.1) (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1) tubeHighChartZ_smooth.contDiffOn
    (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.2.1)
    (tubeActualHighMask_smooth high e Q hL hζ hMid hD contDiff_const contDiff_const)

theorem tube_exterior_frozen_gaussian_smooth_dot (e q:ℝ) (X Y:Fin 4→ℝ):
    ContDiffOn ℝ ∞ (tubeExteriorFrozenGaussianDot (shearB e) q X Y) (tubeHighChartOpen e):=by
  unfold tubeExteriorFrozenGaussianDot highResidualExponent
  apply ContDiffOn.cexp
  exact (coeffExponent_smooth (fun i=>highResidualSix_smooth
    (show 0<shearB e by unfold shearB;positivity) i) (highWeights q X Y)).comp
      tubeHighChartP_smooth.contDiffOn (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1)

/-- Actual full scalar times Gaussian jets, with arbitrary constant
spatial vectors X,Y, and NO q^n loss. Compactness is used on the dummy
joint chart only. -/
theorem tube_exterior_frozen_amp_jets_dot (high:Bool) (e Q:ℝ) (j n:ℕ)
    {B ηmax gmin G z₀ z₁:ℝ} (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G)
    (hz₀:0<z₀) (hz₁:0<z₁)
    (hsmall:2*shearB e*(ηmax*G)≤1) (hsmall2:shearB e*(ηmax*G)^2<1)
    {L:ℝ} (hL:0<L) {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {ζ:ℝ→ℝ} (hζ:LowPlateauDot ζ) {FreqMid:ℝ→ℝ} (hMid:ContDiff ℝ ∞ FreqMid)
    {D:ℝ×ℝ→ℝ} (hD:ContDiff ℝ ∞ D):
    ∃ C:ℝ,0<C ∧∀ {R q η g z t:ℝ},1≤R→1≤q→0<z→z≤z₁→0<t→
      gamma (shearB e) (q*z) t=η*g→|t-center (shearB e) (q*z)|≤1/(16*shearB e)→
      tubeExteriorScalarPointDot R q η g z∈tubeHighChartCompact B ηmax gmin G z₀ 1→
      ∀ X Y:Fin 4→ℝ,
      ‖iteratedFDeriv ℝ n (tubeExteriorFrozenAmpDot high e L Q j χ ζ FreqMid D q X Y)
        (tubeExteriorScalarPointDot R q η g z)‖≤
        C*Real.exp (-(1/tubeExteriorDampingConstant (shearB e) z₁)/2*highEnergy q X Y):=by
  let b:=shearB e
  have hb:1≤b:=by unfold b shearB; nlinarith [sq_nonneg e]
  let K:=tubeHighChartCompact B ηmax gmin G z₀ 1
  let O:=tubeHighChartOpen e
  have hK:IsCompact K:=tubeHighChartCompact_isCompact B ηmax gmin G z₀ 1
  have hO:IsOpen O:=tubeHighChartOpen_isOpen e
  have hKO:K⊆O:=tubeHighChartCompact_subset_open e B ηmax gmin G z₀ 1
    hη hgmin hG hz₀ zero_lt_one hsmall hsmall2
  let S:=tubeExteriorFrozenScalarDot high e L Q j χ ζ FreqMid D
  have hs:ContDiffOn ℝ ∞ S O:=tube_exterior_frozen_scalar_smooth_dot high e Q j hL hχ hζ hMid hD
  let c:=1/tubeExteriorDampingConstant b z₁
  have hc:0<c:=by dsimp [c,tubeExteriorDampingConstant];positivity
  let f:=fun (i:Fin 6) (x:TubeHighJointCoord)=>highResidualSix b i (tubeHighChartP x)
  have hf(i:Fin 6):ContDiffOn ℝ ∞ (f i) O:=
    (highResidualSix_smooth (zero_lt_one.trans_le hb) i).comp
      tubeHighChartP_smooth.contDiffOn (fun _ (hx : _ ∈ tubeHighChartOpen e)=>hx.2.1)
  choose A hA hAb using fun k:ℕ=>tube_compact_scalar_jets hO hK hKO hs k
  choose J hJ hJb using fun k:ℕ=>compact_coefficient_gaussian_jets hK hO hKO hf k hc
  let C:=1+∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*J (n-i)
  have hC:0<C:=by
    dsimp [C]
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i).le) (hJ (n-i)).le
  refine ⟨C,hC,?_⟩
  intro R q η g z t hR hq hz hz' ht hg hdet hx X Y
  let x:=tubeExteriorScalarPointDot R q η g z
  let Gf:=tubeExteriorFrozenGaussianDot b q X Y
  have hgSm:ContDiffOn ℝ ∞ Gf O:=tube_exterior_frozen_gaussian_smooth_dot e q X Y
  let E:=highEnergy q X Y
  have hE:0≤E:=highEnergy_nonneg _ _ _
  have hP:tubeHighChartP x=(((1/R)/q,(1/R)*q),((1/q,gamma b (q*z) t),z)):=by
    unfold x tubeExteriorScalarPointDot
    exact tubePhysicalChartPoint_exactP hg
  have hcoef:coeffExponent f (highWeights q X Y) x=highResidualExponent b q X Y (tubeHighChartP x):=rfl
  have hdec:(coeffExponent f (highWeights q X Y) x).re≤-c*E:=by
    rw [hcoef,hP]
    exact tube_exterior_physical_decay_dot hb hR hq hz hz' hdet X Y
  have hGj(k:ℕ):‖iteratedFDeriv ℝ k Gf x‖≤J k*Real.exp (-(c/2)*E):=
    hJb k (highWeights q X Y) E x hx hE (highWeights_bound hq X Y) hdec
  have hI(k:ℕ):iteratedFDerivWithin ℝ k S O x=iteratedFDeriv ℝ k S x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hs.of_le (by simp)).contDiffAt (hO.mem_nhds (hKO hx))) (hKO hx)
  have hG(k:ℕ):iteratedFDerivWithin ℝ k Gf O x=iteratedFDeriv ℝ k Gf x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hgSm.of_le (by simp)).contDiffAt (hO.mem_nhds (hKO hx))) (hKO hx)
  have hSG:iteratedFDerivWithin ℝ n (fun p=>S p*Gf p) O x=
      iteratedFDeriv ℝ n (fun p=>S p*Gf p) x:=
    iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      (((hs.mul hgSm).of_le (by simp)).contDiffAt (hO.mem_nhds (hKO hx))) (hKO hx)
  have hL:=norm_iteratedFDerivWithin_mul_le (x:=x) hs hgSm hO.uniqueDiffOn (hKO hx)
    (show (n:ℕ∞ω)≤∞ by simp)
  simp_rw [hSG,hI,hG] at hL
  rw [neg_div]
  change ‖iteratedFDeriv ℝ n (fun p=>S p*Gf p) x‖≤C*Real.exp (-(c/2)*E)
  calc
    _≤∑ i∈Finset.range (n+1),(n.choose i:ℝ)*‖iteratedFDeriv ℝ i S x‖*
      ‖iteratedFDeriv ℝ (n-i) Gf x‖:=hL
    _≤∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*(J (n-i)*Real.exp (-(c/2)*E)):=by
      exact Finset.sum_le_sum fun i _=>mul_le_mul
        (mul_le_mul_of_nonneg_left (hAb i x hx) (by positivity))
        (hGj (n-i)) (norm_nonneg _) (mul_nonneg (by positivity) (hA i).le)
    _≤_:=by
      simp only [←mul_assoc,←Finset.sum_mul]
      unfold C
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

#print axioms tube_exterior_physical_decay_dot
#print axioms tube_exterior_scalar_point_mem_dot
#print axioms tube_exterior_frozen_scalar_smooth_dot
#print axioms tube_exterior_frozen_gaussian_smooth_dot
#print axioms tube_exterior_frozen_amp_jets_dot
end Wigner.Opposing.Tube
