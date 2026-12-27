module
public import PaperOneTrapassoLongPairGap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperOneTrapassoProxyIntegrationByParts
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Actual smooth long pair kernel estimate (positive separations)

Literal analytic Lemma 4.7 of Trapasso arXiv:2612.40076v1: the
fixed-gap curvature proxy supplies a positive monotone denominator
for oscillatory integration by parts on the true closed interaction
interval. Its error is proved from the actual cell stopping rule,
not from a uniform graph estimate. The integration kernel here is
the literal scalar product-kernel integral; its identification as
the composition of bounded Hilbert-space operators and summing
over all dyadic cells are separate tasks.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Real Complex MeasureTheory
open scoped Interval ComplexConjugate

def pairLongSigmaDot (x z : ℝ) : ℝ := if z≤x then 1 else -1

def pairLongPhaseDerivDot (γ γ' : ℝ→ℝ) (x z y : ℝ) : ℝ :=
  tangentHeightDot γ γ' y ((z+y)/2)-tangentHeightDot γ γ' y ((x+y)/2)

theorem pairLong_sigma_abs_dot (x z : ℝ) : |pairLongSigmaDot x z|=1 := by
  unfold pairLongSigmaDot
  split_ifs <;> norm_num

/-- Exact sign-oriented curvature derivative of the actual pair
phase, written on the *closed* interval between its midpoints. -/
theorem pairLong_signed_derivative_integral_dot (γ γ' κ : ℝ→ℝ) (x z y : ℝ)
    (hγ : ∀ a,HasDerivAt γ (γ' a) a)
    (hγ' : ∀ a,HasDerivAt γ' (κ a) a) (hκ : Continuous κ) :
    pairLongSigmaDot x z*pairLongPhaseDerivDot γ γ' x z y =
      ∫ a in pairLongBetweenDot x z y,(a-y)*κ a := by
  have h₁ := pairOscPhase_tangent_derivative_dot γ γ' x z y hγ
  have h₂ := pairOscPhase_curvature_derivative_dot γ γ' κ x z y hγ hγ' hκ
  have hEq : pairLongPhaseDerivDot γ γ' x z y =
      ∫ a in ((z+y)/2)..((x+y)/2),(a-y)*κ a := h₁.unique h₂
  unfold pairLongSigmaDot pairLongBetweenDot
  rw [hEq]
  by_cases hxz : z≤x
  · have hh : (z+y)/2≤(x+y)/2 := by linarith
    rw [ite_eq_left hxz,one_mul,min_eq_right hh,max_eq_left hh,
      intervalIntegral.integral_of_le hh,integral_Icc_eq_integral_Ioc]
  · have hh : (x+y)/2≤(z+y)/2 := by linarith
    rw [ite_eq_right hxz,neg_one_mul,min_eq_left hh,max_eq_right hh,
      intervalIntegral.integral_symm ((x+y)/2) ((z+y)/2),neg_neg,
      intervalIntegral.integral_of_le hh,integral_Icc_eq_integral_Ioc]

/-- The literal product-kernel integral for two positive long cells
in the physical h=1 convention. Its true interaction domain is Y,
not any substitute fixed interval. -/
def pairLongKernelDot (γ : ℝ→ℝ) (a b c d N ε x z : ℝ) : ℂ :=
  ((1/(4*Real.pi^2):ℝ):ℂ)*
    ∫ y in pairLongDomainDot a b c d (N*(b-a)) (N*(d-c)) ε x z,
      proxyPhaseDot (2*Real.pi) (pairOscPhaseDot γ x z) y*(pairLongAmplitudeDot x z y:ℂ)

set_option maxHeartbeats 2000000 in
/-- Actual scalar smooth positive-long pair bound with explicit
absolute constant 18. The stopping data are the original triple
curvature conditions; all interval lengths, amplitude estimates,
fixed gap mass and curvature endpoint error are actual. -/
theorem pairLong_kernel_bound_dot (γ γ' κ : ℝ→ℝ)
    {a b c d N ε x z : ℝ} (hab : a<b) (hcd : c<d) (hts : d-c≤b-a) (hN : 1≤N)
    (hOrder : b≤c ∨ d≤a ∨ (a=c ∧ b=d))
    (hγ : ∀ t,HasDerivAt γ (γ' t) t) (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStopI : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1)
    (hStopJ : (d-c)^2*(∫ t in cellTripleDot c d,κ t)≤1) :
    ‖pairLongKernelDot γ a b c d N ε x z‖ ≤
      18/(N^2*(b-a)*(1+(d-c)^2*gapMassDot (pairLongGapDot a b c d) κ)) := by
  let s := b-a
  let t := d-c
  let R := N*s
  let r := N*t
  let L := pairLongLowerDot a c R r x z
  let U := pairLongUpperDot b d R r ε x z
  let G := pairLongGapDot a b c d
  let M := gapMassDot G κ
  let σ := pairLongSigmaDot x z
  let ψ := pairOscPhaseDot γ x z
  let q := pairLongPhaseDerivDot γ γ' x z
  let φ := pairLongAmplitudeDot x z
  let φ' := pairLongAmplitudeDerivDot x z
  let p := gapProxyDot G κ N t
  let p' : ℝ→ℝ := fun _ => -M
  let D := N/t*(1+t^2*M/2)
  let B := (1/(R*r))/D
  let E := 4*N/t
  let g : ℝ→ℂ := fun y => proxyPhaseDot (2*Real.pi) ψ y*(φ y:ℂ)
  have hs : 0<s := sub_pos.mpr hab
  have ht : 0<t := sub_pos.mpr hcd
  have hn : 0<N := zero_lt_one.trans_le hN
  have hR : 0<R := mul_pos hn hs
  have hr : 0<r := mul_pos hn ht
  have hGM : MeasurableSet G := pairLongGap_measurable_dot a b c d
  have hGI := pairLongGap_continuous_integrable_dot a b c d κ hκ
  have hM : 0≤M := integral_nonneg hκ0
  have hD : 0<D := by
    change 0<N/t*(1+t^2*M/2)
    positivity
  have hB : 0≤B := by positivity
  have hE : 0≤E := by positivity
  have hDen : 0<N^2*s*(1+t^2*M) := by positivity
  change ‖((1/(4*Real.pi^2):ℝ):ℂ)*
      ∫ y in pairLongDomainDot a b c d R r ε x z,g y‖ ≤ 18/(N^2*s*(1+t^2*M))
  by_cases hLU : L≤U
  · rw [pairLongDomain_integral_dot a b c d R r ε x z g hLU]
    have hγC : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    have hγ'C : Continuous γ' := continuous_iff_continuousAt.2 fun t => (hγ' t).continuousAt
    have hqC : ContinuousOn q (uIcc L U) := by
      unfold q pairLongPhaseDerivDot tangentHeightDot
      fun_prop
    have hqD (y : ℝ) (_hy : y∈uIcc L U) : HasDerivAt ψ (q y) y :=
      pairOscPhase_tangent_derivative_dot γ γ' x z y hγ
    have hSeparation (y : ℝ) (hy : y∈uIcc L U) : 0<x-y ∧ 0<z-y := by
      rw [uIcc_of_le hLU] at hy
      have hh := pairLongDomain_closed_data_dot (a:=a) (b:=b) (c:=c) (d:=d)
        (R:=R) (r:=r) (ε:=ε) (x:=x) (z:=z) hy
      exact ⟨hR.trans_le hh.2.2.1.1,hr.trans_le hh.2.2.2.1.1⟩
    have hφ'D (y : ℝ) (hy : y∈uIcc L U) : HasDerivAt φ (φ' y) y :=
      pairLongAmplitude_deriv_dot (hSeparation y hy).1 (hSeparation y hy).2
    have hφ'C : ContinuousOn φ' (uIcc L U) := by
      change ContinuousOn (fun y : ℝ => (x+z-2*y)/((x-y)*(z-y))^2) (uIcc L U)
      have hNum : Continuous (fun y : ℝ=>x+z-2*y) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hDenom : Continuous (fun y : ℝ=>((x-y)*(z-y))^2) :=
        ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id)).pow 2
      exact hNum.continuousOn.div hDenom.continuousOn (fun y hy=>
        pow_ne_zero _ (mul_pos (hSeparation y hy).1 (hSeparation y hy).2).ne')
    have hpD (y : ℝ) (_hy : y∈uIcc L U) : HasDerivAt p (p' y) y :=
      gapProxy_hasDerivAt_dot G κ N t y hGI.1 hGI.2
    have hp'C : ContinuousOn p' (uIcc L U) := continuous_const.continuousOn
    have hp'0 (y : ℝ) (_hy : y∈uIcc L U) : p' y≤0 := neg_nonpos.mpr hM
    have hφBounds (y : ℝ) (hy : y∈uIcc L U) :
        0≤φ y ∧ 0≤φ' y ∧ φ y≤1/(R*r) := by
      rw [uIcc_of_le hLU] at hy
      exact pairLongAmplitude_bounds_dot hR hr hy
    have hProxy (y : ℝ) (hy : y∈uIcc L U) : D≤p y ∧ |p y-σ*q y|≤E := by
      rw [uIcc_of_le hLU] at hy
      have hGap := pairLong_gap_remainder_dot hab hcd hts hN hOrder hy κ hκ hκ0 hStopI hStopJ
      dsimp only at hGap
      let ρ := ∫ a in pairLongBetweenDot x z y\G,(a-y)*κ a
      have hρ0 : 0≤ρ := hGap.2.1
      have hρE : ρ≤E := hGap.2.2.1
      have hqE : σ*q y=(∫ a in G,(a-y)*κ a)+ρ := by
        change pairLongSigmaDot x z*pairLongPhaseDerivDot γ γ' x z y=_
        rw [pairLong_signed_derivative_integral_dot γ γ' κ x z y hγ hγ' hκ]
        exact hGap.1
      exact ⟨gapProxy_positive_lower_dot G κ hn ht hGM
          (fun a _ => hκ0 a) hGap.2.2.2 hGI.1 hGI.2,
        gapProxy_error_dot G κ hn ht hρ0 hρE hqE⟩
    have hp0 (y : ℝ) (hy : y∈uIcc L U) : 0<p y := hD.trans_le (hProxy y hy).1
    have hRatio (y : ℝ) (hy : y∈uIcc L U) : φ y/p y≤B := by
      calc
        _ ≤ (1/(R*r))/p y :=
          div_le_div_of_nonneg_right (hφBounds y hy).2.2 (hp0 y hy).le
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD (hProxy y hy).1
    have hIBP := proxy_positive_ratio_oscillatory_bound_dot hLU
      (show 0<2*Real.pi by positivity) (pairLong_sigma_abs_dot x z) hB hE
      ψ q φ φ' p p' hqD hφ'D hpD hqC hφ'C hp'C
      (fun y hy => (hφBounds y hy).1) (fun y hy => (hφBounds y hy).2.1)
      hp0 hp'0 hRatio (fun y hy => (hProxy y hy).2)
    have hLen : U-L≤2*t := pairLongDomain_length_dot (a:=a) (b:=b) (c:=c) (d:=d)
      (R:=R) (r:=r) (ε:=ε) (x:=x) (z:=z) hLU
    have hFactor : 2/(2*Real.pi)+(U-L)*E≤9*N := by
      have hπ : 1≤Real.pi := by linarith [Real.two_le_pi]
      have hπ' : 2/(2*Real.pi)≤1 :=
        (div_le_one (by positivity)).2 (by linarith)
      have hLenE : (U-L)*E≤2*t*E := mul_le_mul_of_nonneg_right hLen hE
      have hTE : 2*t*E=8*N := by dsimp [E]; field_simp [ht.ne']; ring
      rw [hTE] at hLenE
      linarith
    have hSimple : 9*N*B=9/(N^2*s*(1+t^2*M/2)) := by
      dsimp [B,D,R,r]
      have hm : 0<1+t^2*M/2 := by positivity
      field_simp [hs.ne',ht.ne',hn.ne',hm.ne']
    have hSimpleLe : 9/(N^2*s*(1+t^2*M/2))≤18/(N^2*s*(1+t^2*M)) := by
      apply (div_le_div_iff₀ (by positivity) hDen).2
      nlinarith [mul_pos (sq_pos_of_pos hn) hs]
    have hInt : ‖∫ y in L..U,g y‖≤18/(N^2*s*(1+t^2*M)) := by
      change ‖∫ y in L..U,proxyPhaseDot (2*Real.pi) ψ y*(φ y:ℂ)‖≤_
      calc
        _ ≤ (2/(2*Real.pi)+(U-L)*E)*B := hIBP
        _ ≤ 9*N*B := mul_le_mul_of_nonneg_right hFactor hB
        _ = _ := hSimple
        _ ≤ _ := hSimpleLe
    have hConst : ‖((1/(4*Real.pi^2):ℝ):ℂ)‖≤1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply (div_le_one (by positivity)).2
      nlinarith [Real.two_le_pi,sq_nonneg (Real.pi-1)]
    rw [norm_mul]
    calc
      _ ≤ 1*‖∫ y in L..U,g y‖ := mul_le_mul_of_nonneg_right hConst (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ _ := hInt
  · rw [pairLongDomain_integral_empty_dot a b c d R r ε x z g (lt_of_not_ge hLU),mul_zero,norm_zero]
    exact div_nonneg (by norm_num) hDen.le

#print axioms pairLong_sigma_abs_dot
#print axioms pairLong_signed_derivative_integral_dot
#print axioms pairLong_kernel_bound_dot
end Wigner.PaperOneTrapasso
