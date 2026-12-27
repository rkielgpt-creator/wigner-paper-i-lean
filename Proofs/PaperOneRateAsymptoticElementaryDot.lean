module
public import PaperOneRateAsymptoticOptimizersDot
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

/-! Elementary normalized limits used in the small-width equivalent
following Theorem 5.6. L'Hôpital is used once for tanh(s)-s, avoiding
a higher-order inverse-hyperbolic Taylor theorem. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology Asymptotics
open scoped Topology
local notation "L0" => 𝓝[>] (0:ℝ)

def trialXAsymDot (a s : ℝ) : ℝ := 1/(2*cosh (a*s)^2)

def diagonalShapeAsymDot (p : ℝ) : ℝ := tanh p-p/(cosh p)^2

theorem sinh_scale_ratio_asym_dot (a : ℝ) :
    Tendsto (fun s => sinh (a*s)/s) L0 (𝓝 a) := by
  have h : HasDerivAt (fun s:ℝ => sinh (a*s)) a 0 := by
    simpa only [Function.comp_def,mul_zero,Real.cosh_zero,one_mul,mul_one] using
      (Real.hasDerivAt_sinh (a*0)).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul a)
  apply h.tendsto_slope_zero_right.congr'
  exact Eventually.of_forall fun s => by simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem cosh_scale_limit_asym_dot (a : ℝ) :
    Tendsto (fun s => cosh (a*s)) L0 (𝓝 1) := by
  have h : Continuous (fun s:ℝ => cosh (a*s)) := by fun_prop
  simpa using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds

theorem tanh_scale_ratio_asym_dot (a : ℝ) :
    Tendsto (fun s => tanh (a*s)/s) L0 (𝓝 a) := by
  have h : Tendsto (fun s => (sinh (a*s)/s)/cosh (a*s)) L0 (𝓝 a) := by
    have hh : Tendsto ((fun s:ℝ => sinh (a*s)/s) /
        (fun s:ℝ => cosh (a*s))) L0 (𝓝 a) := by
      simpa only [div_one] using (sinh_scale_ratio_asym_dot a).div
        (cosh_scale_limit_asym_dot a) one_ne_zero
    refine hh.congr' (Eventually.of_forall fun s => ?_)
    simp only [Pi.div_apply]
  apply h.congr'
  exact Eventually.of_forall fun s => by
    change sinh (a*s)/s/cosh (a*s) = tanh (a*s)/s
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [div_eq_mul_inv]
    ring

theorem tanh_sub_self_der_asym_dot (s : ℝ) :
    HasDerivAt (fun t:ℝ => tanh t-t) (-(tanh s)^2) s := by
  have h := ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s)
    (Real.cosh_pos s).ne').sub (hasDerivAt_id' s)
  convert h using 1
  · funext t
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [Pi.sub_apply,Pi.div_apply]
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos s).ne']
    ring

theorem tanh_sub_self_cubic_asym_dot :
    Tendsto (fun s => (tanh s-s)/s^3) L0 (𝓝 (-(1:ℝ)/3)) := by
  have hta : Tendsto (fun s => tanh s/s) L0 (𝓝 1) := by
    simpa using tanh_scale_ratio_asym_dot 1
  have hdiv : Tendsto (fun s => -(tanh s)^2/(3*s^2)) L0 (𝓝 (-(1:ℝ)/3)) := by
    have h : Tendsto (fun s => (-(1:ℝ)/3)*(tanh s/s)^2) L0
        (𝓝 (-(1:ℝ)/3)) := by simpa using (hta.pow 2).const_mul (-(1:ℝ)/3)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    field_simp [(show 0<s from hs).ne']
  have hgg (s : ℝ) : HasDerivAt (fun t:ℝ => t^3) (3*s^2) s := by
    simpa using (hasDerivAt_id' s).fun_pow 3
  have hfa : Tendsto (fun s:ℝ => tanh s-s) L0 (𝓝 0) := by
    have h : Continuous (fun s:ℝ => tanh s-s) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.div Real.continuous_cosh
        (fun x => (Real.cosh_pos x).ne')).sub continuous_id
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun s:ℝ => s^3) L0 (𝓝 0) := by
    have h : Continuous (fun s:ℝ => s^3) := by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsGT
    (Eventually.of_forall tanh_sub_self_der_asym_dot)
    (Eventually.of_forall hgg) ?_ hfa hga hdiv
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mul_pos (by norm_num) (pow_pos (show 0<s from hs) 2)).ne'

theorem tanh_sq_sech_asym_dot (p : ℝ) :
    1-1/(cosh p)^2 = (tanh p)^2 := by
  rw [Real.tanh_eq_sinh_div_cosh,div_pow]
  field_simp [(Real.cosh_pos p).ne']
  nlinarith only [Real.cosh_sq_sub_sinh_sq p]

theorem diagonal_shape_cubic_asym_dot :
    Tendsto (fun s => diagonalShapeAsymDot s/s^3) L0 (𝓝 (2/3:ℝ)) := by
  have hta : Tendsto (fun s => tanh s/s) L0 (𝓝 1) := by
    simpa using tanh_scale_ratio_asym_dot 1
  have h : Tendsto (fun s => (tanh s-s)/s^3+(tanh s/s)^2) L0
      (𝓝 (2/3:ℝ)) := by
    convert tanh_sub_self_cubic_asym_dot.add (hta.pow 2) using 1
    norm_num
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsech := tanh_sq_sech_asym_dot s
  have he : diagonalShapeAsymDot s =
      tanh s-s+s*(tanh s)^2 := by
    unfold diagonalShapeAsymDot
    rw [←hsech]
    field_simp [(Real.cosh_pos s).ne']
    ring
  rw [he]
  field_simp [(show 0<s from hs).ne']

theorem trial_x_domain_asym_dot {a s : ℝ} (ha : 2<a) (hs : 0<s) :
    0<trialXAsymDot a s ∧ trialXAsymDot a s < A s := by
  refine ⟨div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) 2)),?_⟩
  unfold trialXAsymDot
  rw [A_cosh]
  have ht : 2*s<a*s := mul_lt_mul_of_pos_right ha hs
  have hh : cosh (2*s)<cosh (a*s) :=
    Real.cosh_strictMonoOn (show 0≤2*s by positivity)
      (show 0≤a*s from mul_nonneg (by linarith only [ha]) hs.le) ht
  have hp := pow_lt_pow_left₀ hh (Real.cosh_pos (2*s)).le (by norm_num : (2:ℕ)≠0)
  exact div_lt_div_of_pos_left zero_lt_one
    (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) 2))
    (mul_lt_mul_of_pos_left hp (by norm_num))

theorem trial_x_le_half_asym_dot (a s : ℝ) : trialXAsymDot a s ≤ 1/2 := by
  unfold trialXAsymDot
  have h := pow_le_pow_left₀ zero_le_one (Real.one_le_cosh (a*s)) (2:ℕ)
  apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) 2))).mpr
  nlinarith only [h]

theorem marginal_cosh_asym_dot (p : ℝ) :
    marginal 1 1 p = 1/(2*cosh p^2) := by
  have h := A_cosh (p/2)
  unfold A at h
  rw [show 2*(p/2)=p by ring] at h
  exact h

theorem cost_diagonal_shape_asym_dot {p x : ℝ} (hp : 0≤p)
    (hm : marginal 1 1 p=x) : cost 1 x=diagonalShapeAsymDot p := by
  have hx : x=1/(2*cosh p^2) := hm.symm.trans (marginal_cosh_asym_dot p)
  have hx₀ : 0≤x := by
    rw [hx]
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) 2))).le
  have hJ : halfJ x=diagPay p-x*p := diag_adm.opt _ hp hm
  rw [cost_eq hx₀,hJ,hx]
  unfold diagonalShapeAsymDot
  rw [diag_pay p]
  field_simp [(Real.cosh_pos p).ne']

theorem gamma_diagonal_shape_asym_dot {s : ℝ} (hs : 0<s) (hc : s<critical) :
    gamma s=diagonalShapeAsymDot (diagonalOptAsymDot s) := by
  unfold gamma
  have h := diagonalOptAsym_spec_dot hs hc
  exact cost_diagonal_shape_asym_dot ((by positivity : 0≤2*s).trans h.1) h.2.1

theorem scale_tendsto_right_zero_asym_dot {a : ℝ} (ha : 0<a) :
    Tendsto (fun s:ℝ => a*s) L0 L0 := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun s:ℝ => a*s) := by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos ha (show 0<s from hs)

theorem trial_base_cubic_asym_dot (a : ℝ) :
    Tendsto (fun s => (tanh s-2*s*trialXAsymDot a s)/s^3) L0
      (𝓝 (a^2-1/3)) := by
  have h : Tendsto (fun s => (tanh s-s)/s^3+(tanh (a*s)/s)^2) L0
      (𝓝 (a^2-1/3)) := by
    convert tanh_sub_self_cubic_asym_dot.add
      ((tanh_scale_ratio_asym_dot a).pow 2) using 1
    ring
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : tanh s-2*s*trialXAsymDot a s =
      tanh s-s+s*(tanh (a*s))^2 := by
    unfold trialXAsymDot
    rw [←tanh_sq_sech_asym_dot]
    field_simp [(Real.cosh_pos (a*s)).ne']
    ring
  rw [he]
  field_simp [(show 0<s from hs).ne']

theorem trial_halfJ_cubic_asym_dot {a : ℝ} (ha : 0<a) :
    Tendsto (fun s => halfJ (trialXAsymDot a s)/s^3) L0
      (𝓝 (a^3/3)) := by
  have ht := (diagonal_shape_cubic_asym_dot.comp
    (scale_tendsto_right_zero_asym_dot ha)).const_mul (a^3/2)
  have h : Tendsto (fun s => (a^3/2)*(diagonalShapeAsymDot (a*s)/(a*s)^3)) L0
      (𝓝 (a^3/3)) := by
    have ht' : Tendsto (fun s => (a^3/2)*(diagonalShapeAsymDot (a*s)/(a*s)^3)) L0
        (𝓝 (a^3/2*(2/3:ℝ))) :=
      ht.congr' (Eventually.of_forall fun s => by rfl)
    rw [show a^3/2*(2/3:ℝ)=a^3/3 by ring] at ht'
    exact ht'
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0<s := hs
  let x := trialXAsymDot a s
  have hmx : marginal 1 1 (a*s)=x := marginal_cosh_asym_dot _
  have hJ := cost_diagonal_shape_asym_dot (mul_nonneg ha.le hs'.le) hmx
  have hx : 0≤x :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) 2))).le
  rw [cost_eq hx] at hJ
  change _ = halfJ x/s^3
  rw [show halfJ x=diagonalShapeAsymDot (a*s)/2 by linarith only [hJ]]
  field_simp [ha.ne',hs'.ne'] <;> ring

theorem cosh_scale_difference_asym_dot (a s : ℝ) :
    cosh (a*s)-cosh s =
      2*sinh (((a+1)/2)*s)*sinh (((a-1)/2)*s) := by
  let u := ((a+1)/2)*s
  let v := ((a-1)/2)*s
  have h₁ : u+v=a*s := by unfold u v; ring
  have h₂ : u-v=s := by unfold u v; ring
  change cosh (a*s)-cosh s=2*sinh u*sinh v
  rw [←h₁,←h₂,Real.cosh_add,Real.cosh_sub]
  ring

theorem cosh_scale_difference_ratio_asym_dot (a : ℝ) :
    Tendsto (fun s => (cosh (a*s)-cosh s)/s^2) L0 (𝓝 ((a^2-1)/2)) := by
  have h : Tendsto (fun s => 2*(sinh (((a+1)/2)*s)/s)*
      (sinh (((a-1)/2)*s)/s)) L0 (𝓝 ((a^2-1)/2)) := by
    convert ((sinh_scale_ratio_asym_dot ((a+1)/2)).const_mul (2:ℝ)).mul
      (sinh_scale_ratio_asym_dot ((a-1)/2)) using 1
    ring
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [cosh_scale_difference_asym_dot]
  field_simp [(show 0<s from hs).ne']

#print axioms sinh_scale_ratio_asym_dot
#print axioms cosh_scale_limit_asym_dot
#print axioms tanh_scale_ratio_asym_dot
#print axioms tanh_sub_self_der_asym_dot
#print axioms tanh_sub_self_cubic_asym_dot
#print axioms tanh_sq_sech_asym_dot
#print axioms diagonal_shape_cubic_asym_dot
#print axioms trial_x_domain_asym_dot
#print axioms trial_x_le_half_asym_dot
#print axioms marginal_cosh_asym_dot
#print axioms cost_diagonal_shape_asym_dot
#print axioms gamma_diagonal_shape_asym_dot
#print axioms scale_tendsto_right_zero_asym_dot
#print axioms trial_base_cubic_asym_dot
#print axioms trial_halfJ_cubic_asym_dot
#print axioms cosh_scale_difference_asym_dot
#print axioms cosh_scale_difference_ratio_asym_dot
end Wigner.Fock.Rate
