module
public import WignerOpposingTubeSmallInputDot
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! The unequal-energy part of Paper I supplement §6.6, Eq. (6.6).
The old angular phase remains literal: only the signed square-root chart
needed for smooth fixed-rectangle Fourier expansion is added here. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real

def separatedTLowerDot (τ₀ : ℝ) : ℝ :=
  2 * Real.sqrt (1 + τ₀^2/2)

def separatedSlopeLowerDot (τ₀ : ℝ) : ℝ :=
  1/2 - 1/separatedTLowerDot τ₀

def separatedRootBracketDot (t X Y θ : ℝ) : ℝ :=
  (1/2 - 1/t)*X^2 + (1/2 + 1/t)*Y^2 + X*Y*Real.cos θ

/-- Uniformly away from the grazing value 2; independent of the high band q. -/
theorem separatedT_lower_dot {b τ τ₀ γ : ℝ} (hb : 1 ≤ b)
    (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hγ : |γ| ≤ τ/4) :
    2 < separatedTLowerDot τ₀ ∧
      separatedTLowerDot τ₀ ≤ angularT b τ γ ∧
      0 < 1+b*τ^2+2*b*τ*γ := by
  have hτp : 0 < τ := hτ₀.trans_le hτ
  have hbp : 0 ≤ b := by linarith
  have hs : τ₀^2 ≤ τ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ) (show 0 ≤ τ+τ₀ by positivity)]
  have hγl := (abs_le.mp hγ).1
  have htγ : 0 ≤ τ + 4*γ := by linarith
  have hprod := mul_nonneg (mul_nonneg hbp hτp.le) htγ
  have hbp2 : 0 ≤ (b-1)*τ^2 := mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)
  have hrad : 1+τ₀^2/2 ≤ 1+b*τ^2+2*b*τ*γ := by
    nlinarith only [hs,hprod,hbp2]
  have hsmall : 1 < 1+τ₀^2/2 := by nlinarith [sq_pos_of_pos hτ₀]
  have hsqrt : Real.sqrt 1 < Real.sqrt (1+τ₀^2/2) :=
    Real.sqrt_lt_sqrt (by norm_num) hsmall
  rw [Real.sqrt_one] at hsqrt
  refine ⟨?_,?_,(by linarith : 0 < 1+τ₀^2/2).trans_le hrad⟩
  · unfold separatedTLowerDot
    linarith
  · unfold separatedTLowerDot angularT
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)

theorem separated_coefficients_lower_dot {τ₀ t : ℝ} (hT : 2 < separatedTLowerDot τ₀)
    (ht : separatedTLowerDot τ₀ ≤ t) :
    0 < separatedSlopeLowerDot τ₀ ∧
      separatedSlopeLowerDot τ₀ ≤ 1/2-1/t ∧
      separatedSlopeLowerDot τ₀ ≤ 1/2+1/t := by
  have hTp : 0 < separatedTLowerDot τ₀ := by linarith
  have htpos : 0 < t := hTp.trans_le ht
  have hrec : 1/t ≤ 1/separatedTLowerDot τ₀ :=
    one_div_le_one_div_of_le hTp ht
  have hhalf : 1/separatedTLowerDot τ₀ < 1/2 :=
    one_div_lt_one_div_of_lt (by norm_num) hT
  have hq : 0 ≤ 1/t := by positivity
  have hq' : 0 ≤ 1/separatedTLowerDot τ₀ := by positivity
  unfold separatedSlopeLowerDot
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A signed-root chart removes the artificial nonsmoothness of sqrt at 0.
The unequal-energy cutoff is in the absolute root coordinates. -/
theorem separatedRootBracket_lower_dot {t X Y r A : ℝ} (θ : ℝ)
    (hA₁ : A ≤ 1/2-1/t) (hA₂ : A ≤ 1/2+1/t)
    (hr : 0 ≤ r) (hRatio : |Y| ≤ r*|X| ∨ |X| ≤ r*|Y|) :
    (A-r)*(X^2+Y^2) ≤ separatedRootBracketDot t X Y θ := by
  have habs : |X*Y| ≤ r*(X^2+Y^2) := by
    rw [abs_mul]
    rcases hRatio with hy|hx
    · have h := mul_le_mul_of_nonneg_left hy (abs_nonneg X)
      have e : |X| *(r*|X|)=r*X^2 := by
        rw [← sq_abs X]; ring
      rw [e] at h
      nlinarith only [h,mul_nonneg hr (sq_nonneg Y)]
    · have h := mul_le_mul_of_nonneg_right hx (abs_nonneg Y)
      have e : r*|Y| *|Y|=r*Y^2 := by
        rw [← sq_abs Y]; ring
      rw [e] at h
      nlinarith only [h,mul_nonneg hr (sq_nonneg X)]
  have hc : -(r*(X^2+Y^2)) ≤ X*Y*Real.cos θ := by
    have h := calc
      |X*Y*Real.cos θ| = |X*Y| *|Real.cos θ| := abs_mul _ _
      _ ≤ |X*Y| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ r*(X^2+Y^2) := habs
    linarith only [neg_abs_le (X*Y*Real.cos θ),h]
  unfold separatedRootBracketDot
  nlinarith only [hc,mul_le_mul_of_nonneg_right hA₁ (sq_nonneg X),
    mul_le_mul_of_nonneg_right hA₂ (sq_nonneg Y)]

theorem separatedRootBracket_uniform_dot {b τ τ₀ γ X Y r E : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hγ : |γ| ≤ τ/4)
    (hr : 0 ≤ r) (hr' : r ≤ separatedSlopeLowerDot τ₀/2)
    (hE : 0 < E) (hXY : E ≤ X^2+Y^2)
    (hRatio : |Y| ≤ r*|X| ∨ |X| ≤ r*|Y|) (θ : ℝ) :
    0 < separatedSlopeLowerDot τ₀*E/2 ∧
      separatedSlopeLowerDot τ₀*E/2 ≤
        separatedRootBracketDot (angularT b τ γ) X Y θ := by
  obtain ⟨hT,ht,_⟩ := separatedT_lower_dot hb hτ₀ hτ hγ
  obtain ⟨hA,h1,h2⟩ := separated_coefficients_lower_dot hT ht
  have hL := separatedRootBracket_lower_dot θ h1 h2 hr hRatio
  have h : separatedSlopeLowerDot τ₀/2 ≤ separatedSlopeLowerDot τ₀-r := by linarith
  refine ⟨by positivity,?_⟩
  calc
    _ = (separatedSlopeLowerDot τ₀/2)*E := by ring
    _ ≤ (separatedSlopeLowerDot τ₀/2)*(X^2+Y^2) :=
      mul_le_mul_of_nonneg_left hXY (by positivity)
    _ ≤ (separatedSlopeLowerDot τ₀-r)*(X^2+Y^2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := hL

/-- Actual full phase, including the high-band pure radial phases.
The factor K is R for the intermediate band and R q² for the high
band. The additive temporal phase is τR, and angular order n is real
here so integer and natural orders are both immediate specializations. -/
def separatedRootPhaseDot (b τ R K η X Y θ n g : ℝ) : ℝ :=
  τ*R + angularPhaseInGamma b τ (K*X^2) (K*Y^2) θ (η*g) +
    η*g*(K*X*Y-Real.sqrt ((K*X^2)*(K*Y^2)))*Real.cos θ - n*θ

theorem separatedRootPhase_eq_actual_dot (b τ R η θ n g : ℝ) {K X Y : ℝ}
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    separatedRootPhaseDot b τ R K η X Y θ n g =
      τ*R+angularPhaseInGamma b τ (K*X^2) (K*Y^2) θ (η*g)-n*θ := by
  have hs : Real.sqrt ((K*X^2)*(K*Y^2))=K*X*Y := by
    rw [show (K*X^2)*(K*Y^2)=(K*X*Y)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold separatedRootPhaseDot
  rw [hs]
  ring

/-- Full derivative in the detuning chart gamma=eta*g. This reuses
the actual angularPhase_gamma_derivative and includes the signed-root
continuation, not only a normalized asymptotic phase. -/
theorem separatedRootPhase_g_derivative_dot {b τ R K η X Y θ n g : ℝ}
    (hb : b ≠ 0) (hτ : τ ≠ 0) (hRad : 0 < 1+b*τ^2+2*b*τ*(η*g)) :
    HasDerivAt (separatedRootPhaseDot b τ R K η X Y θ n)
      (K*η*separatedRootBracketDot (angularT b τ (η*g)) X Y θ) g := by
  have hAng := angularPhase_gamma_derivative hb hτ hRad (K*X^2) (K*Y^2) θ
  have hlin := (hasDerivAt_id g).const_mul η
  have hD := hAng.comp g hlin
  have hCorr := (hlin.mul_const
    (K*X*Y-Real.sqrt ((K*X^2)*(K*Y^2)))).mul_const (Real.cos θ)
  have hh := (((hasDerivAt_const g (τ*R)).add hD).add hCorr).sub
    (hasDerivAt_const g (n*θ))
  convert hh using 1
  · rfl
  · unfold separatedRootBracketDot
    simp only [mul_one,zero_add,sub_zero]
    ring

theorem separatedRootPhase_g_uniform_dot {b τ τ₀ R K η X Y θ n g r E : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hγ : |η*g| ≤ τ/4) (hK : 0 < K) (hη : 0 < η)
    (hr : 0 ≤ r) (hr' : r ≤ separatedSlopeLowerDot τ₀/2)
    (hE : 0 < E) (hXY : E ≤ X^2+Y^2)
    (hRatio : |Y| ≤ r*|X| ∨ |X| ≤ r*|Y|) :
    ∃ D : ℝ,
      HasDerivAt (separatedRootPhaseDot b τ R K η X Y θ n) (K*η*D) g ∧
      0 < K*η ∧ separatedSlopeLowerDot τ₀*E/2 ≤ D := by
  have hrad := (separatedT_lower_dot hb hτ₀ hτ hγ).2.2
  have hderiv := separatedRootPhase_g_derivative_dot (R:=R) (K:=K)
    (X:=X) (Y:=Y) (θ:=θ) (n:=n) (by linarith : b≠0)
    (ne_of_gt (hτ₀.trans_le hτ)) hrad
  exact ⟨_,hderiv,by positivity,
    (separatedRootBracket_uniform_dot hb hτ₀ hτ hγ hr hr' hE hXY hRatio θ).2⟩

/-- Angular T and the original gamma chart are exact inverses on the
positive square-root branch. -/
theorem separated_gamma_angularT_dot {b τ γ : ℝ}
    (hb : b ≠ 0) (hτ : τ ≠ 0)
    (hRad : 0 ≤ 1+b*τ^2+2*b*τ*γ) :
    gamma b τ (angularT b τ γ) = γ := by
  unfold gamma angularT
  field_simp [hb,hτ]
  nlinarith only [Real.sq_sqrt hRad]

theorem separatedRootPhase_coefficients_dot {b τ R K η X Y θ n g : ℝ}
    (hb : b ≠ 0) (hτ : τ ≠ 0)
    (hRad : 0 ≤ 1+b*τ^2+2*b*τ*(η*g)) :
    separatedRootPhaseDot b τ R K η X Y θ n g =
      τ*R-alpha b τ (angularT b τ (η*g))*(K*X^2)-
      beta b τ (angularT b τ (η*g))*(K*Y^2)+K*η*g*X*Y*Real.cos θ-n*θ := by
  unfold separatedRootPhaseDot angularPhaseInGamma alpha beta
  rw [separated_gamma_angularT_dot hb hτ hRad]
  ring

theorem separated_intermediate_derivative_dot {b R z η X Y θ n g : ℝ}
    (hb : b ≠ 0) (hz : z ≠ 0)
    (hRad : 0 < 1+b*z^2+2*b*z*(η*g)) :
    HasDerivAt (separatedRootPhaseDot b z R R η X Y θ n)
      (R*η*separatedRootBracketDot (angularT b z (η*g)) X Y θ) g :=
  separatedRootPhase_g_derivative_dot hb hz hRad

theorem separated_high_derivative_dot {b R q z η X Y θ n g : ℝ}
    (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g)) :
    HasDerivAt (separatedRootPhaseDot b (q*z) R (R*q^2) η X Y θ n)
      ((R*q)*(q*η)*separatedRootBracketDot (angularT b (q*z) (η*g)) X Y θ) g := by
  convert separatedRootPhase_g_derivative_dot (R:=R) (K:=R*q^2)
    (X:=X) (Y:=Y) (θ:=θ) (n:=n) hb (mul_ne_zero hq hz) hRad using 1
  ring

#print axioms separatedT_lower_dot
#print axioms separated_coefficients_lower_dot
#print axioms separatedRootBracket_lower_dot
#print axioms separatedRootBracket_uniform_dot
#print axioms separatedRootPhase_eq_actual_dot
#print axioms separatedRootPhase_g_derivative_dot
#print axioms separatedRootPhase_g_uniform_dot
#print axioms separated_gamma_angularT_dot
#print axioms separatedRootPhase_coefficients_dot
#print axioms separated_intermediate_derivative_dot
#print axioms separated_high_derivative_dot

end Wigner.Opposing.Tube
