module
public import WignerOpposingTubeHighDressedAmplitudeDot
public import WignerOpposingTubeHighCollarDot
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! Explicit normalized high/intermediate physical parameter chart.
The six first coordinates are σ/q, σq, 1/q, σ/η, η, g;
the last four are z, U, V, θ.  Even at 1/q=0 and σ/η=0 all
physical residual, spectator and mixed-reciprocal denominators are
proved safe on the compact signed chart, without using the unstable
unscaled formulas. The same q=1 chart handles intermediate bands. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Metric
open scoped ContDiff
open Flandrin.OpposingTemporal.Stationary.Low (mix)

abbrev TubeHighJointCoord:=Fin 10→ℝ

def tubeHighChartP (x:TubeHighJointCoord):HighResidualPoint:=
  ((x 0,x 1),((x 2,x 4*x 5),x 6))
def tubeHighChartZ (x:TubeHighJointCoord):TubeMixData:=
  ((x 0,x 3),(x 6,x 5))
def tubeHighChartX (x:TubeHighJointCoord):Fin 4→ℝ:=
  polarX (Real.sqrt (x 7))
def tubeHighChartY (x:TubeHighJointCoord):Fin 4→ℝ:=
  polarY (Real.sqrt (x 8)) (x 9)

/-- Exact mixed denominator stays nonzero through σ/η=0 for any
positive z and nonzero signed g. No artificially restricted z collar
is necessary for this algebraic normalization. -/
theorem tube_mixed_domain_extended {a v z g:ℝ} (hz:0<z) (hg:g≠0):
    ((a,v),(z,g))∈tubeMixedDomain:=by
  change mix a v z g≠0
  intro he
  by_cases hv:v=0
  · have hr0:(mix a v z g).re=2*z*g:=by simp [mix,hv,Complex.mul_re]
    have hr:2*z*g=0:=by rw [←hr0,he,Complex.zero_re]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hz.ne') hg) hr
  · have hi0:(mix a v z g).im=2*v*z:=by simp [mix,Complex.mul_im,Complex.mul_re]
    have hi:2*v*z=0:=by rw [←hi0,he,Complex.zero_im]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) hv) hz.ne') hi

/-- Positive real normalized denominator and positive imaginary Δ
uniformly on the compact signed-frequency chart, including h=0.
The quadratic identity is the actual denominator with e²=4(b−1). -/
theorem tube_high_scalar_domain_extended {e a r h g z:ℝ}
    (ha:0≤a) (hr:0≤r) (hh:0≤h) (hz:0<z)
    (hg:0<1-shearB e*g^2) (hsmall:2*shearB e*|g|≤1):
    ((a,r),((h,g),z))∈tubeHighScalarDomain e ∧
    ((a,r),((h,g),z))∈highResidualDomain (shearB e):=by
  let b:=shearB e
  have hb:0<b:=by dsimp [b,shearB];positivity
  have hDom:=tube_band_domain_exact (h:=h) hb hz hg
  let P:HighResidualPoint:=((a,r),((h,g),z))
  have hIm:(tubeHighWeightDelta e P).im=z*(1+b+2*b*(r*h)):=by
    simp [P,b,tubeHighWeightDelta,Complex.mul_im]
  have hIm0:0<(tubeHighWeightDelta e P).im:=by rw [hIm];positivity
  have hRe:(tubeHighWeightDen e P).re=4*z^2+4*h^2+8*b*h*z*g+e^2*a^2:=by
    unfold tubeHighWeightDen tubeNormFrequency frequency highRad P b
    simp [pow_two,Complex.mul_re,Complex.mul_im]
    unfold shearB
    ring
  have hγlo:-(1:ℝ)≤2*b*g:=by
    have hm:=mul_le_mul_of_nonneg_left (neg_abs_le g) (show 0≤2*b by positivity)
    nlinarith only [hm,hsmall]
  have hmul:=mul_le_mul_of_nonneg_left hγlo (show 0≤4*h*z by positivity)
  have hz2:0<z^2:=sq_pos_of_ne_zero hz.ne'
  have hRe0:0<(tubeHighWeightDen e P).re:=by
    rw [hRe]
    nlinarith only [hmul,sq_nonneg (h-z),sq_nonneg (e*a),hz2]
  have hδ:tubeHighWeightDelta e P∈Complex.slitPlane:=
    Or.inr hIm0.ne'
  have hD:tubeHighWeightDen e P≠0:=by
    intro he
    rw [he,Complex.zero_re] at hRe0
    exact lt_irrefl 0 hRe0
  exact ⟨⟨hDom,hδ,hD⟩,hDom⟩

def tubeHighChartOpen (e:ℝ):Set TubeHighJointCoord:=
  tubeHighChartP ⁻¹' tubeHighScalarDomain e ∩
  (tubeHighChartP ⁻¹' highResidualDomain (shearB e) ∩
    (tubeHighChartZ ⁻¹' tubeMixedDomain ∩
      ({x|0<x 7}∩{x|0<x 8})))

theorem tubeHighChartP_smooth:ContDiff ℝ ∞ tubeHighChartP:=by
  unfold tubeHighChartP
  fun_prop
theorem tubeHighChartZ_smooth:ContDiff ℝ ∞ tubeHighChartZ:=by
  unfold tubeHighChartZ
  fun_prop

theorem tubeHighChartOpen_isOpen (e:ℝ):IsOpen (tubeHighChartOpen e):=by
  unfold tubeHighChartOpen
  exact ((tubeHighScalarDomain_open e).preimage tubeHighChartP_smooth.continuous).inter
    (((highResidualDomain_open _).preimage tubeHighChartP_smooth.continuous).inter
      ((tubeMixedDomain_open.preimage tubeHighChartZ_smooth.continuous).inter
       ((isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt continuous_const (continuous_apply _)))))

def tubeHighChartCompact (B ηmax gmin G zmin A:ℝ):Set TubeHighJointCoord:=
    closedBall 0 B ∩
    ({x|0≤x 0} ∩ ({x|0≤x 1} ∩ ({x|0≤x 2} ∩
    ({x|0≤x 4} ∩ ({x|x 4≤ηmax} ∩
    ({x|gmin≤|x 5|} ∩ ({x | |x 5| ≤ G} ∩
    ({x|zmin≤x 6} ∩ ({x|A≤x 7} ∩ {x|A≤x 8})))))))))

theorem tubeHighChartCompact_isCompact (B ηmax gmin G zmin A:ℝ):
    IsCompact (tubeHighChartCompact B ηmax gmin G zmin A):=by
  unfold tubeHighChartCompact
  apply IsCompact.inter_right (isCompact_closedBall _ _)
  exact (isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le (continuous_apply _) continuous_const).inter
    ((isClosed_le continuous_const (continuous_abs.comp (continuous_apply _))).inter
    ((isClosed_le (continuous_abs.comp (continuous_apply _)) continuous_const).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_le continuous_const (continuous_apply _))))))))))

theorem tubeHighChartCompact_subset_open (e B ηmax gmin G zmin A:ℝ)
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hz:0<zmin) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1)
    (hsmall2:shearB e*(ηmax*G)^2<1):
    tubeHighChartCompact B ηmax gmin G zmin A⊆tubeHighChartOpen e:=by
  intro x hx
  rcases hx with ⟨hB,ha,hr,hh,hη0,hη1,hg0,hg1,hz0,hU,hV⟩
  have hγ:|x 4*x 5|≤ηmax*G:=by
    rw [abs_mul,abs_of_nonneg hη0]
    exact mul_le_mul hη1 hg1 (abs_nonneg _) hη
  have hb:0<shearB e:=by unfold shearB;positivity
  have hγ0:2*shearB e*|x 4*x 5|≤1:=
    (mul_le_mul_of_nonneg_left hγ (by positivity)).trans hsmall
  have hγ2:(x 4*x 5)^2≤(ηmax*G)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hγp:0<1-shearB e*(x 4*x 5)^2:=by
    nlinarith only [mul_le_mul_of_nonneg_left hγ2 hb.le,hsmall2]
  have hg:x 5≠0:=by
    intro h
    change gmin ≤ |x 5| at hg0
    exact not_le_of_gt hgmin (by simpa only [h,abs_zero] using hg0)
  obtain ⟨hP,hR⟩:=tube_high_scalar_domain_extended (e:=e) ha hr hh (hz.trans_le hz0) hγp hγ0
  exact ⟨hP,hR,tube_mixed_domain_extended (hz.trans_le hz0) hg,hA.trans_le hU,hA.trans_le hV⟩

theorem tubeHighChartX_smooth (e:ℝ) (i:Fin 4):
    ContDiffOn ℝ ∞ (fun x=>tubeHighChartX x i) (tubeHighChartOpen e):=by
  have hR:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>Real.sqrt (x 7)) (tubeHighChartOpen e):=
    (show ContDiff ℝ ∞ (fun x:TubeHighJointCoord=>x 7) from by fun_prop).contDiffOn.sqrt
      (fun x hx=>hx.2.2.2.1.ne')
  fin_cases i <;> simp [tubeHighChartX,polarX] <;> first | exact hR | exact contDiffOn_const

theorem tubeHighChartY_smooth (e:ℝ) (i:Fin 4):
    ContDiffOn ℝ ∞ (fun x=>tubeHighChartY x i) (tubeHighChartOpen e):=by
  have hR:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>Real.sqrt (x 8)) (tubeHighChartOpen e):=
    (show ContDiff ℝ ∞ (fun x:TubeHighJointCoord=>x 8) from by fun_prop).contDiffOn.sqrt
      (fun x hx=>hx.2.2.2.2.ne')
  have hC:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>Real.cos (x 9)) (tubeHighChartOpen e):=by fun_prop
  have hS:ContDiffOn ℝ ∞ (fun x:TubeHighJointCoord=>Real.sin (x 9)) (tubeHighChartOpen e):=by fun_prop
  fin_cases i <;> simp [tubeHighChartY,polarY] <;>
    first | exact hR.mul hC | exact hR.mul hS | exact contDiffOn_const

/-- The exact high physical Gaussian bound on the explicit common
compact joint chart, including the entire smooth normalized mask M.
This carries all scales and free variables before fixing the
physical parameter subspace, so the constants do not depend on q or
the angular index. -/
theorem tube_high_chart_joint_jets (e:ℝ) (j n:ℕ)
    {B ηmax gmin G zmin A:ℝ}
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hz:0<zmin) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1)
    (hsmall2:shearB e*(ηmax*G)^2<1)
    {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {M:TubeHighJointCoord→ℂ} (hM:ContDiffOn ℝ ∞ M (tubeHighChartOpen e)):
    ∃ C c:ℝ,0<C ∧0<c ∧∀{R q z t:ℝ}{x:TubeHighJointCoord},
      x∈tubeHighChartCompact B ηmax gmin G zmin A →
      1≤R →1≤q →0<z →z≤2 →
      |t-center (shearB e) (q*z)|≤1/(16*shearB e) →
      tubeHighChartP x=(((1/R)/q,(1/R)*q),((1/q,gamma (shearB e) (q*z) t),z)) →
      ‖iteratedFDeriv ℝ n (highDressedAmplitude e j q χ tubeHighChartP tubeHighChartZ M
        tubeHighChartX tubeHighChartY) x‖≤
      C*q^n*Real.exp (-c*highPolarEnergy q (Real.sqrt (x 7)) (Real.sqrt (x 8)) (x 9)):=by
  obtain ⟨C,c,hC,hc,hJ⟩:=high_dressed_amplitude_jets e j
    (tubeHighChartCompact_isCompact B ηmax gmin G zmin A)
    (tubeHighChartOpen_isOpen e)
    (tubeHighChartCompact_subset_open e B ηmax gmin G zmin A hη hgmin hG hz hA hsmall hsmall2)
    hχ tubeHighChartP_smooth.contDiffOn (fun _ hx=>hx.1) (fun _ hx=>hx.2.1)
    tubeHighChartZ_smooth.contDiffOn (fun _ hx=>hx.2.2.1)
    hM (tubeHighChartX_smooth e) (tubeHighChartY_smooth e) n
  refine ⟨C,c,hC,hc,?_⟩
  intro R q z t x hx hR hq hz0 hz2 ht hp
  simpa only [tubeHighChartX,tubeHighChartY,high_energy_polar_exact] using
    hJ hx hR hq hz0 hz2 ht hp

/-- For the bounded intermediate scale q=1, the same exact normalized
physical residual and scalar are smooth on any positive compact z
interval. Compactness gives a common all-order bound with p=1,
so no high-q Gaussian loss is inserted. -/
theorem tube_intermediate_chart_jets (e:ℝ) (j n:ℕ)
    {B ηmax gmin G zmin A:ℝ}
    (hη:0≤ηmax) (hgmin:0<gmin) (hG:0≤G) (hz:0<zmin) (hA:0<A)
    (hsmall:2*shearB e*(ηmax*G)≤1)
    (hsmall2:shearB e*(ηmax*G)^2<1)
    {χ:ℝ→ℂ} (hχ:ContDiff ℝ ∞ χ)
    {M:TubeHighJointCoord→ℂ} (hM:ContDiffOn ℝ ∞ M (tubeHighChartOpen e)):
    ∃ C:ℝ,0<C ∧∀x∈tubeHighChartCompact B ηmax gmin G zmin A,
      ‖iteratedFDeriv ℝ n (highDressedAmplitude e j 1 χ tubeHighChartP tubeHighChartZ M
        tubeHighChartX tubeHighChartY) x‖≤C:=by
  have hb:0<shearB e:=by unfold shearB;positivity
  have hPS : MapsTo tubeHighChartP (tubeHighChartOpen e) (tubeHighScalarDomain e) :=
    fun _ hx => hx.1
  have hPR : MapsTo tubeHighChartP (tubeHighChartOpen e) (highResidualDomain (shearB e)) :=
    fun _ hx => hx.2.1
  have hZD : MapsTo tubeHighChartZ (tubeHighChartOpen e) tubeMixedDomain :=
    fun _ hx => hx.2.2.1
  have hS:=highDressedScalar_smooth e j (U:=tubeHighChartOpen e) hχ
    tubeHighChartP_smooth.contDiffOn hPS hPR tubeHighChartZ_smooth.contDiffOn hZD hM
  have hE:=high_joint_exp_smooth hb 1 (U:=tubeHighChartOpen e)
    tubeHighChartP_smooth.contDiffOn hPR (tubeHighChartX_smooth e) (tubeHighChartY_smooth e)
  exact tube_compact_scalar_jets (tubeHighChartOpen_isOpen e)
    (tubeHighChartCompact_isCompact B ηmax gmin G zmin A)
    (tubeHighChartCompact_subset_open e B ηmax gmin G zmin A hη hgmin hG hz hA hsmall hsmall2)
    (hS.mul hE) n

#print axioms tube_mixed_domain_extended
#print axioms tube_high_scalar_domain_extended
#print axioms tubeHighChartOpen_isOpen
#print axioms tubeHighChartCompact_isCompact
#print axioms tubeHighChartCompact_subset_open
#print axioms tubeHighChartX_smooth
#print axioms tubeHighChartY_smooth
#print axioms tube_high_chart_joint_jets
#print axioms tube_intermediate_chart_jets
end Wigner.Opposing.Tube
