module
public import WignerOpposingTubeCoordinatesDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


/-! Literal small-input angular phase, competing-detuning derivative
and the quadratic critical-value identity in supplement (6.10)–(6.12). -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real

def angularG (u v θ : ℝ) : ℝ := (u+v)/2+Real.sqrt (u*v)*Real.cos θ

def phaseInT (b τ R u v θ t : ℝ) : ℝ :=
  τ*R-t*(u-v)/(4*b*τ)+(u+v)/(2*b*τ)+
    (t^2/4-1-b*τ^2)*angularG u v θ/(2*b*τ)

def criticalT (u v θ : ℝ) : ℝ := (u-v)/angularG u v θ

def phaseCriticalValue (b τ R u v θ : ℝ) : ℝ :=
  τ*(R-angularG u v θ/2)+u*v*(Real.sin θ)^2/(2*b*τ*angularG u v θ)

theorem angular_square_identity {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (θ : ℝ) :
    4*angularG u v θ*(u+v-angularG u v θ)-(u-v)^2 =
      4*u*v*(Real.sin θ)^2 := by
  calc
    _ = 4*u*v-4*(Real.sqrt (u*v))^2*(Real.cos θ)^2 := by unfold angularG; ring
    _ = _ := by
      rw [Real.sq_sqrt (mul_nonneg hu hv)]
      linear_combination -4*u*v*(Real.sin_sq_add_cos_sq θ)

/-- Exact completion of the full t phase before any oscillatory estimate.
The center and value are literally (6.12), not a stationary approximation. -/
theorem phaseInT_complete_square {b τ : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (R θ t : ℝ)
    (hG : angularG u v θ ≠ 0) :
    phaseInT b τ R u v θ t =
      phaseCriticalValue b τ R u v θ +
        angularG u v θ*(t-criticalT u v θ)^2/(8*b*τ) := by
  let G := angularG u v θ
  have hIdentity := angular_square_identity hu hv θ
  change 4*G*(u+v-G)-(u-v)^2=4*u*v*(Real.sin θ)^2 at hIdentity
  change G ≠ 0 at hG
  unfold phaseInT phaseCriticalValue criticalT
  change τ*R-t*(u-v)/(4*b*τ)+(u+v)/(2*b*τ)+
      (t^2/4-1-b*τ^2)*G/(2*b*τ) =
      τ*(R-G/2)+u*v*(Real.sin θ)^2/(2*b*τ*G)+G*(t-(u-v)/G)^2/(8*b*τ)
  calc
    _ = τ*(R-G/2)+(4*G*(u+v-G)-(u-v)^2)/(8*b*τ*G)+
        G*(t-(u-v)/G)^2/(8*b*τ) := by field_simp [hb,hτ,hG] <;> ring
    _ = _ := by rw [hIdentity]; field_simp [hb,hτ,hG] <;> ring

theorem phaseInT_derivative {b τ u v : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (R θ t : ℝ) (hG : angularG u v θ ≠ 0) :
    HasDerivAt (fun w : ℝ => phaseInT b τ R u v θ w)
      (angularG u v θ*(t-criticalT u v θ)/(4*b*τ)) t := by
  have heq := fun w : ℝ => phaseInT_complete_square hb hτ hu hv R θ w hG
  have hlin := (hasDerivAt_id t).sub (hasDerivAt_const t (criticalT u v θ))
  have h := (hasDerivAt_const t (phaseCriticalValue b τ R u v θ)).add
    (((hlin.fun_pow 2).const_mul (angularG u v θ)).div_const (8*b*τ))
  convert h using 1
  · funext w
    simpa using heq w
  · simp only [Pi.sub_apply,id_eq,Nat.cast_ofNat,sub_zero,Nat.reduceSub,pow_one]
    field_simp [hb,hτ] <;> ring

theorem angularG_scale {R u v : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hv : 0 ≤ v) (θ : ℝ) :
    angularG (R*u) (R*v) θ = R*angularG u v θ := by
  unfold angularG
  rw [show (R*u)*(R*v)=R^2*(u*v) by ring,Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR]
  ring

/-- Rescaled critical value with the original energy variables
u=R U, v=R q²ρ² W, τ=q z. -/
theorem low_critical_value {b R q z ρ U W : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hq : 0 < q) (hz : 0 < z) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (θ : ℝ) (hG : angularG U (q^2*ρ^2*W) θ ≠ 0) :
    phaseCriticalValue b (q*z) R (R*U) (R*(q^2*ρ^2*W)) θ =
      R*q*(z*(1-angularG U (q^2*ρ^2*W) θ/2)+
        ρ^2*U*W*(Real.sin θ)^2/(2*b*z*angularG U (q^2*ρ^2*W) θ)) := by
  unfold phaseCriticalValue
  rw [angularG_scale hR.le hU (by positivity)]
  field_simp [hb.ne',hR.ne',hq.ne',hz.ne',hG] <;> ring

theorem angularG_scaled_input {η U W : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hW : 0 ≤ W) (θ : ℝ) :
    angularG U (η^2*W) θ =
      U/2+η^2*W/2+η*Real.sqrt (U*W)*Real.cos θ := by
  unfold angularG
  rw [show U*(η^2*W)=η^2*(U*W) by ring,Real.sqrt_mul (sq_nonneg η),Real.sqrt_sq hη]
  ring

/-- Exact positive critical coefficient and t*=2+O(qρ) in the
small-input-energy range. Explicit constants for a compact positive
output-energy interval and compact nonnegative W. -/
theorem criticalT_small_input {η U W u0 U1 W1 : ℝ}
    (hu0 : 0 < u0) (hU0 : u0 ≤ U) (hU1 : U ≤ U1)
    (hW0 : 0 ≤ W) (hW1 : W ≤ W1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hsmall : η*Real.sqrt (U1*W1) ≤ u0/4) (θ : ℝ) :
    U/4 ≤ angularG U (η^2*W) θ ∧
      |criticalT U (η^2*W) θ-2| ≤
        (8*(W1+Real.sqrt (U1*W1))/u0)*η := by
  have hU : 0 < U := hu0.trans_le hU0
  have hU1' : 0 ≤ U1 := hU.le.trans hU1
  have hW1' : 0 ≤ W1 := hW0.trans hW1
  let M := Real.sqrt (U1*W1)
  let G := angularG U (η^2*W) θ
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (U*W) ≤ M :=
    Real.sqrt_le_sqrt (mul_le_mul hU1 hW1 hW0 hU1')
  have hγeq := angularG_scaled_input hη hU.le hW0 θ
  change G=U/2+η^2*W/2+η*Real.sqrt (U*W)*Real.cos θ at hγeq
  have hcos : |η*Real.sqrt (U*W)*Real.cos θ| ≤ η*M := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ η*Real.sqrt (U*W))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left hsqrt hη)
  have hGlo : U/4 ≤ G := by
    rw [hγeq]
    nlinarith only [(abs_le.mp hcos).1,hsmall,hU0,show 0 ≤ η^2*W by positivity]
  have hG0 : 0 < G := (by linarith only [hU] : 0 < U/4).trans_le hGlo
  refine ⟨hGlo,?_⟩
  have hηW : η^2*W ≤ η*W1 := by
    have hη2 : η^2 ≤ η := by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη')]
    exact mul_le_mul hη2 hW1 hW0 hη
  change |(U-η^2*W)/G-2| ≤ (8*(W1+M)/u0)*η
  rw [show (U-η^2*W)/G-2 =
      ((-2)*(η^2*W)+(-2)*(η*Real.sqrt (U*W)*Real.cos θ))/G by
    apply (eq_div_iff hG0.ne').mpr
    field_simp [hG0.ne'] <;> nlinarith only [hγeq]]
  rw [abs_div,abs_of_pos hG0]
  have hnum : |(-2)*(η^2*W)+(-2)*(η*Real.sqrt (U*W)*Real.cos θ)| ≤
      2*η*(W1+M) := by
    calc
      _ ≤ |(-2)*(η^2*W)|+|(-2)*(η*Real.sqrt (U*W)*Real.cos θ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul (-2) (η^2*W),abs_mul (-2) (η*Real.sqrt (U*W)*Real.cos θ),abs_of_nonneg (by positivity : 0 ≤ η^2*W)]
        norm_num
        simp only [abs_mul] at hcos
        nlinarith only [hηW,hcos]
  have hden : u0/4 ≤ G := by linarith only [hGlo,hU0]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (by field_simp [hu0.ne'] <;> ring)

def angularT (b τ γ : ℝ) : ℝ :=
  2*Real.sqrt (1+b*τ^2+2*b*τ*γ)

def angularPhaseInGamma (b τ u v θ γ : ℝ) : ℝ :=
  -((angularT b τ γ-2)/(4*b*τ)-γ/2)*u -
    (-(angularT b τ γ+2)/(4*b*τ)-γ/2)*v +
    γ*Real.sqrt (u*v)*Real.cos θ

theorem angularT_derivative {b τ γ : ℝ} (hRad : 0 < 1+b*τ^2+2*b*τ*γ) :
    HasDerivAt (fun w : ℝ => angularT b τ w) (4*b*τ/angularT b τ γ) γ := by
  have hlin := (hasDerivAt_const γ (1+b*τ^2)).add
    ((hasDerivAt_id γ).const_mul (2*b*τ))
  have hh := (hlin.sqrt hRad.ne').const_mul 2
  convert hh using 1
  · rfl
  · simp [angularT]
    field_simp [show Real.sqrt (1+b*τ^2+2*b*τ*γ) ≠ 0 by positivity] <;> ring

theorem angularPhase_gamma_derivative {b τ γ : ℝ} (hb : b ≠ 0) (hτ : τ ≠ 0)
    (hRad : 0 < 1+b*τ^2+2*b*τ*γ) (u v θ : ℝ) :
    HasDerivAt (fun w : ℝ => angularPhaseInGamma b τ u v θ w)
      ((1/2-1/angularT b τ γ)*u+(1/2+1/angularT b τ γ)*v+
        Real.sqrt (u*v)*Real.cos θ) γ := by
  have hh := angularT_derivative (b:=b) (τ:=τ) (γ:=γ) hRad
  have h1 := ((((hh.sub (hasDerivAt_const γ 2)).div_const (4*b*τ)).sub
      ((hasDerivAt_id γ).div_const 2)).const_mul (-u))
  have h2 := (((((hh.add (hasDerivAt_const γ 2)).neg).div_const (4*b*τ)).sub
      ((hasDerivAt_id γ).div_const 2)).const_mul (-v))
  have h3 := ((hasDerivAt_id γ).mul_const (Real.sqrt (u*v))).mul_const (Real.cos θ)
  convert (h1.add h2).add h3 using 1
  · funext x
    simp [angularPhaseInGamma] <;> ring
  · have ht0 : angularT b τ γ ≠ 0 := by unfold angularT; positivity
    field_simp [hb,hτ,ht0] <;> ring

def normalizedDetuningDerivative (q ρ t U W θ : ℝ) : ℝ :=
  (1/2-1/t)*U/q+(1/2+1/t)*q*ρ^2*W+ρ*Real.sqrt (U*W)*Real.cos θ

theorem low_angular_gamma_derivative {b q z ρ R U W γ η g : ℝ}
    (hb : b ≠ 0) (hq : 0 < q) (hz : 0 < z) (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hγ : γ=η*g)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*γ) (θ : ℝ) :
    HasDerivAt (fun w : ℝ => angularPhaseInGamma b (q*z) (R*U) (R*q^2*ρ^2*W) θ (η*w))
      (R*q*η*normalizedDetuningDerivative q ρ (angularT b (q*z) γ) U W θ) g := by
  have hτ : q*z ≠ 0 := by positivity
  have hh := angularPhase_gamma_derivative hb hτ hRad (R*U) (R*q^2*ρ^2*W) θ
  rw [hγ] at hh
  have h := hh.comp g ((hasDerivAt_id g).const_mul η)
  convert h using 1
  · rfl
  · rw [← hγ]
    unfold normalizedDetuningDerivative
    rw [show (R*U)*(R*q^2*ρ^2*W)=(R*q*ρ)^2*(U*W) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ R*q*ρ)]
    field_simp [hq.ne'] <;> ring

theorem rationalized_low_coefficient {b q z γ t : ℝ}
    (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) (ht : 0 < t)
    (hγ : gamma b (q*z) t = γ) :
    (1/2-1/t)/q = 2*b*(q*z^2+2*z*γ)/(t*(t+2)) := by
  have h := gamma_identity (t:=t) hb (mul_ne_zero hq hz)
  rw [hγ] at h
  field_simp [hq,ht.ne',show t+2 ≠ 0 by positivity] <;>
    nlinarith only [h]

def detuningRatioCutoff (u0 U1 W1 : ℝ) : ℝ :=
  1+240*(2*W1+Real.sqrt (U1*W1))/u0

/-- For sufficiently small input relative to angular detuning, the
two unbalanced detuning ranges retain a nonzero g-gradient.
This is actual estimate (6.10) with explicit constants. -/
theorem normalized_detuning_separation {b q z γ t ρ U W u0 U1 W1 : ℝ}
    (hb : 1 ≤ b) (hq : 0 < q) (hq' : q ≤ 1) (hz : 1/2 ≤ z) (hz' : z ≤ 2)
    (ht : 1 ≤ t) (ht' : t ≤ 3) (hγ : gamma b (q*z) t = γ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hu0 : 0 < u0) (hU0 : u0 ≤ U) (hU1 : U ≤ U1)
    (hW0 : 0 ≤ W) (hW1 : W ≤ W1)
    (hratio : ρ*detuningRatioCutoff u0 U1 W1 ≤ |γ|) (θ : ℝ) :
    (|γ| ≤ q/32 → u0*q/120 ≤ |normalizedDetuningDerivative q ρ t U W θ|) ∧
    (16*q ≤ |γ| → u0* |γ| / 20 ≤ |normalizedDetuningDerivative q ρ t U W θ|) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hz0 : 0 < z := by linarith
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hU : 0 < U := hu0.trans_le hU0
  have hU1' : 0 ≤ U1 := hU.le.trans hU1
  have hW1' : 0 ≤ W1 := hW0.trans hW1
  let E := |γ|
  let M := Real.sqrt (U1*W1)
  let A := 2*b*(q*z^2+2*z*γ)/(t*(t+2))
  let N := (1/2+1/t)*q*ρ^2*W+ρ*Real.sqrt (U*W)*Real.cos θ
  have hE : 0 ≤ E := abs_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hDt : 0 < t*(t+2) := by positivity
  have hDt' : t*(t+2) ≤ 15 := by
    have hh := mul_le_mul ht' (show t+2 ≤ 3+2 by linarith) (by positivity : 0 ≤ t+2) (by norm_num : (0:ℝ)≤3)
    norm_num at hh
    exact hh
  have hsplit : normalizedDetuningDerivative q ρ t U W θ = A*U+N := by
    unfold normalizedDetuningDerivative A N
    rw [show (1/2-1/t)*U/q = ((1/2-1/t)/q)*U by ring,
      rationalized_low_coefficient hb0.ne' hq.ne' hz0.ne' ht0 hγ]
    ring
  have htinv : 1/t ≤ 1 := (div_le_iff₀ ht0).mpr (by simpa using ht)
  have hρ2 : ρ^2 ≤ ρ := by nlinarith only [mul_nonneg hρ (sub_nonneg.mpr hρ')]
  have hρW : q*ρ^2*W ≤ ρ*W1 := by
    have hqρ : q*ρ^2 ≤ ρ := by
      nlinarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg ρ),hρ2]
    exact mul_le_mul hqρ hW1 hW0 hρ
  have hN1 : (1/2+1/t)*q*ρ^2*W ≤ 2*ρ*W1 := by
    have hmul := mul_le_mul (show 1/2+1/t ≤ 2 by linarith) hρW
      (show 0 ≤ q*ρ^2*W by positivity) (by norm_num : (0:ℝ)≤2)
    linarith only [hmul]
  have hN2 : |ρ*Real.sqrt (U*W)*Real.cos θ| ≤ ρ*M := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ*Real.sqrt (U*W))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hU1 hW1 hW0 hU1')) hρ)
  have hNsmall : |N| ≤ u0*E/240 := by
    have hN : |N| ≤ (2*W1+M)*ρ := by
      unfold N
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (by positivity : 0 ≤ (1/2+1/t)*q*ρ^2*W)]
      nlinarith only [hN1,hN2]
    have hRatio : ρ*(1+240*(2*W1+M)/u0) ≤ E := hratio
    have hcut : (2*W1+M)*ρ ≤ u0*E/240 := by
      have hh := mul_le_mul_of_nonneg_left hRatio hu0.le
      have heq : u0*(ρ*(1+240*(2*W1+M)/u0)) =
          u0*ρ+240*(2*W1+M)*ρ := by field_simp [hu0.ne'] <;> ring
      rw [heq] at hh
      nlinarith only [hh,mul_nonneg hu0.le hρ]
    exact hN.trans hcut
  have hγbound : -E ≤ γ ∧ γ ≤ E := ⟨neg_abs_le _,le_abs_self _⟩
  have hzsqlo : 1/4 ≤ z^2 := by nlinarith only [hz,sq_nonneg (z-1/2)]
  have hzsqhi : z^2 ≤ 4 := by
    have hh := pow_le_pow_left₀ hz0.le hz' 2
    norm_num at hh
    exact hh
  constructor
  · intro hsmall
    change E ≤ q/32 at hsmall
    have hAraw : q/8 ≤ q*z^2+2*z*γ := by
      have h1 := mul_le_mul_of_nonneg_left hzsqlo hq.le
      have h2 := mul_le_mul_of_nonneg_left hγbound.1 (show 0 ≤ 2*z by positivity)
      have h3 := mul_le_mul_of_nonneg_right hz' hE
      nlinarith only [h1,h2,h3,hsmall]
    have hA : q/60 ≤ A := by
      unfold A
      apply (le_div_iff₀ hDt).mpr
      have h1 := mul_le_mul_of_nonneg_left hDt' (show 0 ≤ q/60 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hAraw (show 0 ≤ 2*b by positivity)
      nlinarith only [h1,h2,mul_nonneg hq.le (sub_nonneg.mpr hb)]
    have hlead : u0*q/60 ≤ A*U := by
      have hh := mul_le_mul hA hU0 hu0.le (show 0 ≤ A by linarith [hq])
      nlinarith only [hh]
    have herr := (abs_le.mp hNsmall).1
    have hη := mul_le_mul_of_nonneg_left hsmall hu0.le
    rw [hsplit]
    apply le_trans _ (le_abs_self _)
    nlinarith only [hlead,herr,hη,mul_nonneg hu0.le hq.le]
  · intro hlarge
    change 16*q ≤ E at hlarge
    have htri : |2*z*γ| ≤ |q*z^2+2*z*γ|+|q*z^2| := by
      have hh := abs_add_le (q*z^2+2*z*γ) (-(q*z^2))
      rw [show q*z^2+2*z*γ+-(q*z^2)=2*z*γ by ring,abs_neg] at hh
      exact hh
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*z),abs_of_nonneg (by positivity : 0 ≤ q*z^2)] at htri
    have hraw : 3*E/4 ≤ |q*z^2+2*z*γ| := by
      have h1 := mul_le_mul_of_nonneg_left hzsqhi hq.le
      have h2 := mul_le_mul_of_nonneg_right hz hE
      nlinarith only [htri,h1,h2,hlarge]
    have hA : E/10 ≤ |A| := by
      unfold A
      rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b),abs_of_pos hDt]
      apply (le_div_iff₀ hDt).mpr
      have h1 := mul_le_mul_of_nonneg_left hDt' (show 0 ≤ E/10 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hraw (show 0 ≤ 2*b by positivity)
      nlinarith only [h1,h2,mul_nonneg hE (sub_nonneg.mpr hb)]
    have hlead : u0*E/10 ≤ |A*U| := by
      rw [abs_mul,abs_of_pos hU]
      have hh := mul_le_mul hA hU0 hu0.le (abs_nonneg _)
      nlinarith only [hh]
    have htri' : |A*U| ≤ |A*U+N|+|N| := by
      have hh := abs_add_le (A*U+N) (-N)
      rw [add_neg_cancel_right,abs_neg] at hh
      exact hh
    rw [hsplit]
    nlinarith only [hlead,htri',hNsmall,mul_nonneg hu0.le hE]

#print axioms phaseInT_complete_square
#print axioms phaseInT_derivative
#print axioms low_critical_value
#print axioms criticalT_small_input
#print axioms angularPhase_gamma_derivative
#print axioms low_angular_gamma_derivative
#print axioms rationalized_low_coefficient
#print axioms normalized_detuning_separation

end Wigner.Opposing.Tube
