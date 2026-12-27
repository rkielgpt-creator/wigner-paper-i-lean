module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Positive-proxy oscillatory integration by parts

A literal elementary analytic ingredient of Trapasso arXiv:2612.40076v1
Lemma 4.7, independent proof in Lean. The proxy p is not ψ′; we need
only its closeness to a fixed sign of ψ′ and positivity, with a
nondecreasing amplitude/proxy quotient. In particular ψ′ may vanish.
The smooth interval data and their bounds must be obtained from actual
separated stopping cells independently. No pair, Schur, Cotlar, or graph
norm bound is assumed or claimed here.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Complex Set MeasureTheory
open scoped Interval

def proxyPhaseDot (lam : ℝ) (ψ : ℝ→ℝ) (x : ℝ) : ℂ :=
  Complex.exp (((lam*ψ x:ℝ):ℂ)*Complex.I)

def proxyPhaseDerivDot (lam : ℝ) (ψ ψ' : ℝ→ℝ) (x : ℝ) : ℂ :=
  (((lam*ψ' x:ℝ):ℂ)*Complex.I)*proxyPhaseDot lam ψ x

theorem proxyPhase_hasDerivAt_dot {lam x : ℝ} {ψ ψ' : ℝ→ℝ}
    (hψ : HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (proxyPhaseDot lam ψ) (proxyPhaseDerivDot lam ψ ψ' x) x := by
  have h := (((hψ.const_mul lam).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (((lam*ψ y:ℝ):ℂ)*Complex.I))
    (proxyPhaseDerivDot lam ψ ψ' x) x
  unfold proxyPhaseDerivDot proxyPhaseDot
  convert h using 1
  push_cast
  ring

theorem proxyPhase_norm_dot (lam : ℝ) (ψ : ℝ→ℝ) (x : ℝ) :
    ‖proxyPhaseDot lam ψ x‖=1 := by
  unfold proxyPhaseDot
  exact Complex.norm_exp_ofReal_mul_I (lam*ψ x)

/-- Derivative integration by parts for a positive nondecreasing real
weight and a unit-modulus complex phase. This is independent of the
size or sign of the phase derivative. -/
theorem proxy_weighted_derivative_bound_dot {a b lam : ℝ} (hab : a≤b)
    (ψ ψ' w w' : ℝ→ℝ)
    (hψ : ∀ x∈uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hw : ∀ x∈uIcc a b, HasDerivAt w (w' x) x)
    (hψ' : ContinuousOn ψ' (uIcc a b)) (hw' : ContinuousOn w' (uIcc a b))
    (hw0 : ∀ x∈uIcc a b, 0≤w x) (hw'0 : ∀ x∈uIcc a b, 0≤w' x) :
    ‖∫ x in a..b, (w x:ℂ)*proxyPhaseDerivDot lam ψ ψ' x‖≤2*w b := by
  let W : ℝ→ℂ := fun x => (w x:ℂ)
  let W' : ℝ→ℂ := fun x => (w' x:ℂ)
  let Z := proxyPhaseDot lam ψ
  let Z' := proxyPhaseDerivDot lam ψ ψ'
  have hDW (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt W (W' x) x :=
    (hw x hx).ofReal_comp
  have hDZ (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt Z (Z' x) x :=
    proxyPhase_hasDerivAt_dot (hψ x hx)
  have hWC : ContinuousOn W (uIcc a b) := fun x hx =>
    (hDW x hx).continuousAt.continuousWithinAt
  have hZC : ContinuousOn Z (uIcc a b) := fun x hx =>
    (hDZ x hx).continuousAt.continuousWithinAt
  have hW'C : ContinuousOn W' (uIcc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hw'
  have hZ'C : ContinuousOn Z' (uIcc a b) := by
    change ContinuousOn (fun x : ℝ => (((lam*ψ' x:ℝ):ℂ)*Complex.I)*Z x) _
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuous_const.continuousOn.mul hψ')).mul continuous_const.continuousOn).mul hZC
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hDW hDZ hW'C.intervalIntegrable hZ'C.intervalIntegrable
  have hFTC : (∫ x in a..b,w' x)=w b-w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hw hw'.intervalIntegrable
  have hZNorm (x : ℝ) : ‖Z x‖=1 := proxyPhase_norm_dot lam ψ x
  have hEnd (x : ℝ) (hx : x∈uIcc a b) : ‖W x*Z x‖=w x := by
    rw [norm_mul,hZNorm,mul_one]
    simp only [W,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw0 x hx)]
  have hIntNorm : ‖∫ x in a..b,W' x*Z x‖ ≤ w b-w a := by
    calc
      _ ≤ ∫ x in a..b,‖W' x*Z x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b,w' x := by
        apply intervalIntegral.integral_congr
        intro x hx
        change ‖W' x*Z x‖=w' x
        rw [norm_mul,hZNorm,mul_one]
        simp only [W',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw'0 x hx)]
      _ = _ := hFTC
  change ‖∫ x in a..b,W x*Z' x‖≤_
  rw [hParts]
  calc
    _ ≤ ‖W b*Z b-W a*Z a‖+‖∫ x in a..b,W' x*Z x‖ := norm_sub_le _ _
    _ ≤ (‖W b*Z b‖+‖W a*Z a‖)+(w b-w a) :=
      add_le_add (norm_sub_le _ _) hIntNorm
    _ = _ := by
      rw [hEnd b (right_mem_uIcc),hEnd a (left_mem_uIcc)]
      ring

/-- Main positive-proxy oscillatory estimate. We never divide by ψ′,
which may vanish; the actual ratio w satisfies w*p=φ and the actual
error |p−σψ′|≤E. Choosing lam=2π and the paper's p gives the literal
integration-by-parts and remainder bound used for pair kernels. -/
theorem proxy_oscillatory_integral_bound_dot {a b lam σ B E : ℝ}
    (hab : a≤b) (hlam : 0<lam) (hσ : |σ|=1) (hB : 0≤B) (_hE : 0≤E)
    (ψ ψ' φ p w w' : ℝ→ℝ)
    (hψ : ∀ x∈uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hw : ∀ x∈uIcc a b, HasDerivAt w (w' x) x)
    (hψ' : ContinuousOn ψ' (uIcc a b)) (hw' : ContinuousOn w' (uIcc a b))
    (hp : ContinuousOn p (uIcc a b))
    (hw0 : ∀ x∈uIcc a b, 0≤w x) (hw'0 : ∀ x∈uIcc a b, 0≤w' x)
    (hwB : ∀ x∈uIcc a b, w x≤B) (hwp : ∀ x∈uIcc a b,w x*p x=φ x)
    (hErr : ∀ x∈uIcc a b,|p x-σ*ψ' x|≤E) :
    ‖∫ x in a..b,proxyPhaseDot lam ψ x*(φ x:ℂ)‖≤
      (2/lam+(b-a)*E)*B := by
  let W : ℝ→ℂ := fun x => (w x:ℂ)
  let Z := proxyPhaseDot lam ψ
  let Z' := proxyPhaseDerivDot lam ψ ψ'
  let c : ℂ := (σ:ℂ)/((lam:ℂ)*Complex.I)
  let R : ℝ→ℂ := fun x => W x*Z x*((p x-σ*ψ' x:ℝ):ℂ)
  have hWC : ContinuousOn W (uIcc a b) := fun x hx =>
    ((hw x hx).ofReal_comp).continuousAt.continuousWithinAt
  have hZC : ContinuousOn Z (uIcc a b) := fun x hx =>
    (proxyPhase_hasDerivAt_dot (lam:=lam) (hψ x hx)).continuousAt.continuousWithinAt
  have hZ'C : ContinuousOn Z' (uIcc a b) := by
    change ContinuousOn (fun x : ℝ => (((lam*ψ' x:ℝ):ℂ)*Complex.I)*Z x) _
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuous_const.continuousOn.mul hψ')).mul continuous_const.continuousOn).mul hZC
  have hRC : ContinuousOn R (uIcc a b) :=
    (hWC.mul hZC).mul (Complex.continuous_ofReal.comp_continuousOn
      (hp.sub (continuous_const.continuousOn.mul hψ')))
  have hPoint (x : ℝ) (hx : x∈uIcc a b) :
      Z x*(φ x:ℂ)=c*(W x*Z' x)+R x := by
    have hrel : (w x:ℂ)*(p x:ℂ)=(φ x:ℂ) := by exact_mod_cast hwp x hx
    rw [← hrel]
    dsimp only [c,W,Z',R,proxyPhaseDerivDot,Z]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlam.ne',Complex.I_ne_zero]
    ring
  have hIntegral :
      (∫ x in a..b,Z x*(φ x:ℂ)) =
        c*(∫ x in a..b,W x*Z' x)+(∫ x in a..b,R x) := by
    calc
      _ = ∫ x in a..b,c*(W x*Z' x)+R x := by
        apply intervalIntegral.integral_congr
        exact hPoint
      _ = (∫ x in a..b,c*(W x*Z' x))+(∫ x in a..b,R x) :=
        intervalIntegral.integral_add ((hWC.mul hZ'C).intervalIntegrable.const_mul c)
          hRC.intervalIntegrable
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hDeriv : ‖∫ x in a..b,W x*Z' x‖≤2*B :=
    (proxy_weighted_derivative_bound_dot hab ψ ψ' w w' hψ hw hψ' hw' hw0 hw'0).trans
      (mul_le_mul_of_nonneg_left (hwB b right_mem_uIcc) (by norm_num))
  have hc : ‖c‖=1/lam := by
    simp only [c,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      hσ,abs_of_pos hlam,Complex.norm_I,mul_one]
  have hRPoint (x : ℝ) (hx : x∈Icc a b) : ‖R x‖≤B*E := by
    have hx' : x∈uIcc a b := by rw [uIcc_of_le hab]; exact hx
    have hz : ‖Z x‖=1 := proxyPhase_norm_dot lam ψ x
    simp only [R,norm_mul,W,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hw0 x hx'),hz,mul_one]
    exact mul_le_mul (hwB x hx') (hErr x hx') (abs_nonneg _) hB
  have hRem : ‖∫ x in a..b,R x‖≤(b-a)*(B*E) := by
    calc
      _ ≤ ∫ x in a..b,‖R x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _x in a..b,B*E :=
        intervalIntegral.integral_mono_on hab hRC.norm.intervalIntegrable
          (continuous_const.intervalIntegrable a b) hRPoint
      _ = _ := by simp; ring
  change ‖∫ x in a..b,Z x*(φ x:ℂ)‖≤_
  rw [hIntegral]
  calc
    _ ≤ ‖c*(∫ x in a..b,W x*Z' x)‖+‖∫ x in a..b,R x‖ := norm_add_le _ _
    _ ≤ (1/lam)*(2*B)+(b-a)*(B*E) := by
      rw [norm_mul,hc]
      exact add_le_add (mul_le_mul_of_nonneg_left hDeriv (by positivity)) hRem
    _ = _ := by ring

/-- The actual quotient φ/p has the sign properties needed above when
φ≥0, φ′≥0, p>0 and p′≤0. No monotonicity of the true ψ′ is imposed. -/
theorem proxy_positive_ratio_oscillatory_bound_dot {a b lam σ B E : ℝ}
    (hab : a≤b) (hlam : 0<lam) (hσ : |σ|=1) (hB : 0≤B) (hE : 0≤E)
    (ψ ψ' φ φ' p p' : ℝ→ℝ)
    (hψ : ∀ x∈uIcc a b, HasDerivAt ψ (ψ' x) x)
    (hφ : ∀ x∈uIcc a b, HasDerivAt φ (φ' x) x)
    (hp : ∀ x∈uIcc a b, HasDerivAt p (p' x) x)
    (hψ' : ContinuousOn ψ' (uIcc a b)) (hφ' : ContinuousOn φ' (uIcc a b))
    (hp' : ContinuousOn p' (uIcc a b))
    (hφ0 : ∀ x∈uIcc a b, 0≤φ x) (hφ'0 : ∀ x∈uIcc a b, 0≤φ' x)
    (hp0 : ∀ x∈uIcc a b, 0<p x) (hp'0 : ∀ x∈uIcc a b, p' x≤0)
    (hRatio : ∀ x∈uIcc a b,φ x/p x≤B)
    (hErr : ∀ x∈uIcc a b,|p x-σ*ψ' x|≤E) :
    ‖∫ x in a..b,proxyPhaseDot lam ψ x*(φ x:ℂ)‖≤
      (2/lam+(b-a)*E)*B := by
  let w : ℝ→ℝ := fun x => φ x/p x
  let w' : ℝ→ℝ := fun x => (φ' x*p x-φ x*p' x)/(p x)^2
  have hw (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt w (w' x) x :=
    (hφ x hx).div (hp x hx) (hp0 x hx).ne'
  have hφC : ContinuousOn φ (uIcc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hpC : ContinuousOn p (uIcc a b) := fun x hx =>
    (hp x hx).continuousAt.continuousWithinAt
  have hw'C : ContinuousOn w' (uIcc a b) :=
    ((hφ'.mul hpC).sub (hφC.mul hp')).div (hpC.pow 2)
      fun x hx => pow_ne_zero 2 (hp0 x hx).ne'
  have hw0 (x : ℝ) (hx : x∈uIcc a b) : 0≤w x :=
    div_nonneg (hφ0 x hx) (hp0 x hx).le
  have hw'0 (x : ℝ) (hx : x∈uIcc a b) : 0≤w' x := by
    change 0≤(φ' x*p x-φ x*p' x)/(p x)^2
    apply div_nonneg _ (sq_nonneg _)
    linarith [mul_nonneg (hφ'0 x hx) (hp0 x hx).le,
      mul_nonpos_of_nonneg_of_nonpos (hφ0 x hx) (hp'0 x hx)]
  have hwp (x : ℝ) (hx : x∈uIcc a b) : w x*p x=φ x :=
    div_mul_cancel₀ _ (hp0 x hx).ne'
  exact proxy_oscillatory_integral_bound_dot hab hlam hσ hB hE ψ ψ' φ p w w'
    hψ hw hψ' hw'C hpC hw0 hw'0 hRatio hwp hErr

#print axioms proxyPhase_hasDerivAt_dot
#print axioms proxyPhase_norm_dot
#print axioms proxy_weighted_derivative_bound_dot
#print axioms proxy_oscillatory_integral_bound_dot
#print axioms proxy_positive_ratio_oscillatory_bound_dot
end Wigner.PaperOneTrapasso
