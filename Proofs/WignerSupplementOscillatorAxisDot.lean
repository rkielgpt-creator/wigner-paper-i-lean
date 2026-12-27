module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Actual normalization and sign of the single-oscillator Cayley
multiplier used on the axes in Supplement (5.1),(5.3).
The author's verified-source FixedHermiteMultiplier.coeff_cayley is
(1-s i)^(-1) ((1+s i)/(1-s i))^k for positive phase +i s q.
The paper uses negative phase, hence s=-ax.  The normalization below
is the positive sqrt(1+s²), and the logarithmic generator curvature
is +2 a³ as stated, not the opposite sign. -/

open Complex

namespace Wigner.SupplementPV

noncomputable def normalizedOscillatorCoeffDot (k : ℕ) (s : ℝ) : ℂ :=
  (Real.sqrt (1+s^2):ℂ)*(1-(s:ℂ)*I)⁻¹ *
    ((1+(s:ℂ)*I)/(1-(s:ℂ)*I))^k

private theorem complex_denominator_ne_dot (s : ℝ) : (1-(s:ℂ)*I) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr

private theorem arctan_unit_phase_dot (s : ℝ) :
    exp ((Real.arctan s:ℂ)*I) = (1+(s:ℂ)*I)/(Real.sqrt (1+s^2):ℂ) := by
  have hpos : 0 < Real.sqrt (1+s^2) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]
  push_cast
  field_simp [show (Real.sqrt (1+s^2):ℂ) ≠ 0 by exact_mod_cast hpos.ne']

theorem normalizedOscillatorCoeff_exp_dot (k : ℕ) (s : ℝ) :
    normalizedOscillatorCoeffDot k s = exp (((2*k+1:ℕ):ℂ)*(Real.arctan s:ℂ)*I) := by
  let r : ℂ := Real.sqrt (1+s^2)
  let p : ℂ := 1+(s:ℂ)*I
  let q : ℂ := 1-(s:ℂ)*I
  let z : ℂ := exp ((Real.arctan s:ℂ)*I)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0:ℝ) < 1+s^2)).ne'
  have hq : q ≠ 0 := complex_denominator_ne_dot s
  have hz : z=p/r := arctan_unit_phase_dot s
  have hrr : r^2 = (1+s^2:ℝ) := by
    dsimp [r]
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1+s^2)
  have hpq : p*q = r^2 := by
    rw [hrr]
    dsimp [p,q]
    push_cast
    calc
      _ = 1-((s:ℂ)^2)*I^2 := by ring
      _ = _ := by rw [I_sq]; ring
  have hzr : z*r=p := by rw [hz,div_mul_cancel₀ _ hr]
  have hzq : z*q=r := by
    rw [hz,div_mul_eq_mul_div,hpq,pow_two,mul_div_cancel_right₀ _ hr]
  have hzq' : r*q⁻¹=z := by rw [← div_eq_mul_inv,div_eq_iff hq]; exact hzq.symm
  have hz2 : p/q=z^2 := by
    apply (div_eq_iff hq).mpr
    rw [pow_two,mul_assoc,hzq,hzr]
  change r*q⁻¹*(p/q)^k = _
  rw [hzq',hz2,← pow_mul, mul_comm z,← pow_succ]
  dsimp [z]
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Actual oscillator rotation generator coefficient on P=aI, with the
negative Weyl chirp sign (s=-ax). -/
noncomputable def oscillatorLieCoeffDot (a x : ℝ) : ℝ :=
  -a/(1+(a*x)^2)

theorem oscillatorLieCoeff_derivative_dot (a x : ℝ) :
    HasDerivAt (oscillatorLieCoeffDot a)
      (2*a^3*x/(1+(a*x)^2)^2) x := by
  have h : HasDerivAt (fun t : ℝ => 1+(a*t)^2) (2*a^2*x) x := by
    convert (((hasDerivAt_id x).const_mul a).pow 2).const_add 1 using 1
    · rfl
    · simp only [id_eq];ring
  have hq : 1+(a*x)^2 ≠ 0 := by positivity
  convert (hasDerivAt_const x (-a)).div h hq using 1
  · rfl
  · field_simp [hq]
    ring

theorem oscillatorLieCoeff_second_at_zero_dot (a : ℝ) :
    HasDerivAt (deriv (oscillatorLieCoeffDot a)) (2*a^3) 0 := by
  have he : deriv (oscillatorLieCoeffDot a) =
      fun x => 2*a^3*x/(1+(a*x)^2)^2 := funext fun x => (oscillatorLieCoeff_derivative_dot a x).deriv
  rw [he]
  have hb := (((hasDerivAt_id (0:ℝ)).const_mul a).pow 2).const_add 1
  have hc := hb.pow 2
  have ha := (hasDerivAt_id (0:ℝ)).const_mul (2*a^3)
  convert ha.div hc (by norm_num : (1+(a*0)^2)^2 ≠ 0) using 1
  · rfl
  · norm_num

theorem oscillatorLieCoeff_second_positive_dot (a : ℝ) (ha : 0 < a) :
    0 < deriv (deriv (oscillatorLieCoeffDot a)) 0 := by
  rw [(oscillatorLieCoeff_second_at_zero_dot a).deriv]
  positivity

/-- Exact scalar logarithmic derivative, retaining 2k+1 and the sign
of the negative chirp; the positive generator curvature follows above. -/
theorem normalizedOscillatorCoeff_derivative_dot (k : ℕ) (a x : ℝ) :
    HasDerivAt (fun t => normalizedOscillatorCoeffDot k (-a*t))
      (I*((2*k+1:ℕ):ℂ)*(oscillatorLieCoeffDot a x:ℂ)*
        normalizedOscillatorCoeffDot k (-a*x)) x := by
  have h := (Real.hasDerivAt_arctan (-a*x)).comp x ((hasDerivAt_id x).const_mul (-a))
  have hc := h.ofReal_comp
  have hm := ((hc.const_mul ((2*k+1:ℕ):ℂ)).mul_const I).cexp
  simp_rw [normalizedOscillatorCoeff_exp_dot]
  convert hm using 1
  · rfl
  · unfold oscillatorLieCoeffDot
    simp only [Function.comp_apply]
    push_cast
    have hn : (1+((a*x:ℝ):ℂ)^2) ≠ 0 := by
      exact_mod_cast (show 1+(a*x)^2 ≠ 0 by positivity)
    field_simp [hn]

#print axioms normalizedOscillatorCoeff_exp_dot
#print axioms oscillatorLieCoeff_derivative_dot
#print axioms oscillatorLieCoeff_second_at_zero_dot
#print axioms oscillatorLieCoeff_second_positive_dot
#print axioms normalizedOscillatorCoeff_derivative_dot

end Wigner.SupplementPV

