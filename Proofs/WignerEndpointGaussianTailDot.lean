module
public import CarrierLocalError
public import CarrierLocal

@[expose] public section

/-!
OUR-ADAPTATION of the exact current Paper I, Lemma 3.7 (PDF pp.18--20),
using the real-axis Gaussian comparison of CarrierLocalError. Unlike the
whole-line moment proof, the proper-domain weighted moment need not be
globally bounded: a convex supporting lower bound gives exponential
growth at worst. The estimates below explicitly absorb that growth and
do not assume a bounded extension of the Wigner operator.
This is source-only until the pinned Mathlib 4.37.1 replay.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

theorem endpointGaussianFactor_real_norm_dot (M x y : ℝ) :
    ‖gaussianFactor M (x:ℂ) y‖ = exp (-M*(y-x)^2) := by
  rw [norm_gaussianFactor]
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, add_zero, exp_zero, one_mul]

/-- For M≥1 the original Gaussian absorbs any fixed exponential growth,
leaving three quarters of its mass exponent. The constant depends on
the displacement of the center, not on M or the height. -/
theorem endpointGaussian_expGrowth_dot {M A a x y : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) :
    exp (-M*(y-x)^2) * exp (A*|y-a|) ≤
      exp (A^2+A*|x-a|) * exp (-(3*M/4)*(y-x)^2) := by
  have ht : |y-a| ≤ |y-x|+|x-a| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (y-x) (x-a)
  have ht' := mul_le_mul_of_nonneg_left ht hA
  have hq : A*|y-x| ≤ (y-x)^2/4+A^2 := by
    have h := sq_nonneg (|y-x|/2-A)
    rw [sub_sq, div_pow, sq_abs] at h
    nlinarith only [h]
  have hm : (y-x)^2 ≤ M*(y-x)^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (sq_nonneg (y-x))
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  linarith only [ht',hq,hm]

/-- The integrals exist under the actual global growth bound supplied by
the supporting line, even when the function was not truncated at infinity. -/
theorem endpointGaussian_growth_integrable_dot {g : ℝ → ℂ} {M A C a x : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg : AEStronglyMeasurable g volume)
    (hb : ∀ y, ‖g y‖ ≤ C*exp (A*|y-a|)) :
    Integrable (fun y => gaussianFactor M (x:ℂ) y*g y) := by
  let K := C*exp (A^2+A*|x-a|)
  have hpos : 0 < 3*M/4 := by linarith
  have hi : Integrable (fun y : ℝ => K*exp (-(3*M/4)*(y-x)^2)) :=
    ((integrable_exp_neg_mul_sq hpos).comp_sub_right x).const_mul _
  have hcont : Continuous (gaussianFactor M (x:ℂ)) := by
    unfold gaussianFactor
    fun_prop
  refine hi.mono' (hcont.aestronglyMeasurable.mul hg) ?_
  filter_upwards with y
  rw [norm_mul, endpointGaussianFactor_real_norm_dot]
  calc
    _ ≤ exp (-M*(y-x)^2)*(C*exp (A*|y-a|)) :=
      mul_le_mul_of_nonneg_left (hb y) (exp_pos _).le
    _ = C*(exp (-M*(y-x)^2)*exp (A*|y-a|)) := by ring
    _ ≤ C*(exp (A^2+A*|x-a|)*exp (-(3*M/4)*(y-x)^2)) :=
      mul_le_mul_of_nonneg_left (endpointGaussian_expGrowth_dot hM hA) hC
    _ = _ := by unfold K; ring

/-- With the center within r/4 of the endpoint and a point outside the
r-neighborhood, the surviving quarter of the Gaussian contributes
the explicit gap 9r²/64. -/
theorem endpointGaussian_far_growth_dot {M A a x y r : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hr : 0 < r)
    (hx : |x-a| ≤ r/4) (hy : r < |y-a|) :
    exp (-M*(y-x)^2)*exp (A*|y-a|) ≤
      exp (A^2+A*r/4)*exp (-(9*r^2/64)*M)*exp (-(M/2)*(y-x)^2) := by
  have hd : 3*r/4 ≤ |y-x| := by
    have ht : |y-a| ≤ |y-x|+|x-a| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (y-x) (x-a)
    linarith only [ht,hx,hy]
  have hd2 := pow_le_pow_left₀ (show 0 ≤ 3*r/4 by positivity) hd 2
  rw [sq_abs] at hd2
  have hc := mul_le_mul_of_nonneg_left hx hA
  have hM0 : 0 ≤ M := by linarith
  have hq := mul_le_mul_of_nonneg_left hd2 hM0
  calc
    _ ≤ exp (A^2+A*|x-a|)*exp (-(3*M/4)*(y-x)^2) :=
      endpointGaussian_expGrowth_dot hM hA
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      nlinarith only [hc,hq]

/-- Endpoint-local comparison with a nonuniform exterior height.
The near error E is arbitrary; far exponential growth is paid before
taking the normalized Gaussian integral. -/
theorem endpointGaussian_local_error_dot {h g : ℝ → ℂ} {M A C E a x r : ℝ}
    (hM : 1 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hr : 0 < r) (hx : |x-a| ≤ r/4)
    (hi : Integrable (fun y => gaussianFactor M (x:ℂ) y*g y))
    (hj : Integrable (fun y => gaussianFactor M (x:ℂ) y*h y))
    (hnear : ∀ y, |y-a| ≤ r → ‖g y-h y‖ ≤ E)
    (hfar : ∀ y, r < |y-a| → ‖g y-h y‖ ≤ C*exp (A*|y-a|)) :
    ‖gaussianH g M x-gaussianH h M x‖ ≤
      √2 * (E+C*exp (A^2+A*r/4)*exp (-(9*r^2/64)*M)) := by
  let K := C*exp (A^2+A*r/4)*exp (-(9*r^2/64)*M)
  let L := E+K
  let F := fun y => gaussianFactor M (x:ℂ) y*g y
  let G := fun y => gaussianFactor M (x:ℂ) y*h y
  have hM' : 0 < M := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have hmi : Integrable (fun y : ℝ => L*exp (-(M/2)*(y-x)^2)) :=
    ((integrable_exp_neg_mul_sq (half_pos hM')).comp_sub_right x).const_mul _
  have hp (y : ℝ) : ‖F y-G y‖ ≤ L*exp (-(M/2)*(y-x)^2) := by
    unfold F G
    rw [← mul_sub,norm_mul,endpointGaussianFactor_real_norm_dot]
    rcases le_or_gt |y-a| r with hy|hy
    · have hg : exp (-M*(y-x)^2) ≤ exp (-(M/2)*(y-x)^2) :=
        exp_le_exp.mpr (by nlinarith only [mul_nonneg hM'.le (sq_nonneg (y-x))])
      calc
        _ ≤ exp (-M*(y-x)^2)*E := mul_le_mul_of_nonneg_left (hnear y hy) (exp_pos _).le
        _ ≤ exp (-(M/2)*(y-x)^2)*E := mul_le_mul_of_nonneg_right hg hE
        _ = E*exp (-(M/2)*(y-x)^2) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (exp_pos _).le
    · calc
        _ ≤ exp (-M*(y-x)^2)*(C*exp (A*|y-a|)) :=
          mul_le_mul_of_nonneg_left (hfar y hy) (exp_pos _).le
        _ = C*(exp (-M*(y-x)^2)*exp (A*|y-a|)) := by ring
        _ ≤ C*(exp (A^2+A*r/4)*exp (-(9*r^2/64)*M)*exp (-(M/2)*(y-x)^2)) :=
          mul_le_mul_of_nonneg_left (endpointGaussian_far_growth_dot hM hA hr hx hy) hC
        _ = K*exp (-(M/2)*(y-x)^2) := by unfold K; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (exp_pos _).le
  have hInt := (norm_integral_le_integral_norm (F-G)).trans
    (integral_mono (hi.sub hj).norm hmi hp)
  have hsq : √(M/π)*√(π/(M/2)) = √2 := by
    rw [← sqrt_mul (by positivity), show M/π*(π/(M/2)) = 2 by field_simp]
  change ‖((√(M/π):ℝ):ℂ)*(∫ y, F y) - ((√(M/π):ℝ):ℂ)*(∫ y, G y)‖ ≤ _
  rw [← mul_sub, ← integral_sub hi hj, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hInt (sqrt_nonneg _)).trans_eq ?_
  rw [integral_const_mul,integral_sub_right_eq_self (fun y : ℝ => exp (-(M/2)*y^2)) x,
    integral_gaussian,mul_left_comm,←hsq]
  unfold L K
  ring

/-- Combine the weighted-moment estimate and comparison error into the
same eventual Gaussian decay statement required by Lemma 3.3(ii). -/
theorem endpointGaussian_decay_transfer_dot {h : ℝ → ℂ} {g : ℝ → ℝ → ℂ}
    {a r A C D E c d : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hc : 0 < c) (hd : 0 < d)
    (hM : ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ r/4 →
      Integrable (fun y => gaussianFactor M (x:ℂ) y*g M y) ∧
      Integrable (fun y => gaussianFactor M (x:ℂ) y*h y) ∧
      ‖gaussianH (g M) M x‖ ≤ D*exp (-c*M))
    (hnear : ∀ᶠ M : ℝ in atTop, ∀ y, |y-a| ≤ r → ‖g M y-h y‖ ≤ E*exp (-d*M))
    (hfar : ∀ᶠ M : ℝ in atTop, ∀ y, r < |y-a| → ‖g M y-h y‖ ≤ C*exp (A*|y-a|)) :
    ∃ γ K : ℝ, 0 < γ ∧
      ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x-a| ≤ r/4 →
        ‖gaussianH h M x‖ ≤ K*exp (-γ*M) := by
  let γ := min c (min d (9*r^2/64))
  let K := D+√2*(E+C*exp (A^2+A*r/4))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγc : γ ≤ c := min_le_left _ _
  have hγd : γ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hγr : γ ≤ 9*r^2/64 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ,K,hγ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hM,hnear,hfar] with M h1 hm hn hf
  intro x hx
  obtain ⟨hi,hj,hdc⟩ := hm x hx
  have h0 : 0 ≤ M := by linarith
  have hb1 : exp (-c*M) ≤ exp (-γ*M) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hγc h0])
  have hb2 : exp (-d*M) ≤ exp (-γ*M) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hγd h0])
  have hb3 : exp (-(9*r^2/64)*M) ≤ exp (-γ*M) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hγr h0])
  have hcmp := endpointGaussian_local_error_dot h1 hA hC
    (mul_nonneg hE (exp_pos _).le) hr hx hi hj hn hf
  calc
    ‖gaussianH h M x‖ ≤ ‖gaussianH h M x-gaussianH (g M) M x‖+‖gaussianH (g M) M x‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ √2*(E*exp (-d*M)+C*exp (A^2+A*r/4)*exp (-(9*r^2/64)*M))+D*exp (-c*M) := by
      rw [norm_sub_rev]
      exact add_le_add hcmp hdc
    _ ≤ √2*(E*exp (-γ*M)+C*exp (A^2+A*r/4)*exp (-γ*M))+D*exp (-γ*M) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hb2 hE)
        (mul_le_mul_of_nonneg_left hb3 (by positivity))) (sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hb1 hD)
    _ = _ := by unfold K; ring

#print axioms endpointGaussianFactor_real_norm_dot
#print axioms endpointGaussian_expGrowth_dot
#print axioms endpointGaussian_growth_integrable_dot
#print axioms endpointGaussian_far_growth_dot
#print axioms endpointGaussian_local_error_dot
#print axioms endpointGaussian_decay_transfer_dot
end Wigner.NegativeCorrection
