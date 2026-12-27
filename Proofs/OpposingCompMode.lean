module
public import OpposingCompArc

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {n κ C u : ℝ} {F A B : ℝ → ℂ}

theorem half_arc (hu : 0 < u) (hu' : u ≤ 1) (hn : 1 ≤ n) (hk : 0 < |κ|)
    (he : n = |κ| *u^4) (hF : Continuous F) (hA : Continuous A)
    (hf : ∀ x, ‖F x‖ ≤ C) (ha : ∀ x, ‖A x‖ ≤ C)
    (hd : ∀ x, HasDerivAt A ((κ:ℂ)*(sin x:ℂ)*F x - (n:ℂ)*Complex.I*A x) x) :
    ‖∫ x in (0:ℝ)..π, F x‖ ≤ 30*C*u := by
  have hc := (norm_nonneg _).trans (hf 0)
  have hi : ‖∫ x in u..π-u, F x‖ ≤ 28*C*u := by
    apply (mul_le_mul_iff_right₀ hk).mp
    refine (arc_aux hu hu' hn hF hA ha hd).trans ?_
    rw [he]
    calc
      _ = |κ| * (28*C*u)*u := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu'
  have h₁ : ‖∫ x in (0:ℝ)..u, F x‖ ≤ C*u := by
    simpa only [sub_zero,abs_of_pos hu] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=0) (b:=u) (fun x _ => hf x)
  have h₂ : ‖∫ x in π-u..π, F x‖ ≤ C*u := by
    simpa only [sub_sub_cancel,abs_of_pos hu] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=π-u) (b:=π) (fun x _ => hf x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 u) (hF.intervalIntegrable u π),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable u (π-u)) (hF.intervalIntegrable (π-u) π)]
  exact (norm_add_le _ _).trans ((add_le_add h₁ ((norm_add_le _ _).trans (add_le_add hi h₂))).trans
    (le_of_eq (by ring)))

/-- A mode and the two amplitudes obtained by multiplying or dividing
by the normalized complex angular coefficient. -/
structure Mode (n κ : ℝ) (F A B : ℝ → ℂ) : Prop where
  cont : Continuous F
  anti : Continuous A
  amp : Continuous B
  close : F (2*π) = F 0
  raise : ∀ x, HasDerivAt A ((κ:ℂ)*(sin x:ℂ)*F x - (n:ℂ)*Complex.I*A x) x
  lower : ∀ x, HasDerivAt F ((κ:ℂ)*(sin x:ℂ)*B x - (n:ℂ)*Complex.I*F x) x

theorem Mode.large (h : Mode n κ F A B) (hn : 1 ≤ n) (hk : n ≤ κ)
    (hf : ∀ x, ‖F x‖ ≤ C) (ha : ∀ x, ‖A x‖ ≤ C) :
    ‖∫ x in (0:ℝ)..2*π, F x‖ ≤ 60*C*√(√(n/κ)) := by
  have hn' := zero_lt_one.trans_le hn
  have hk' := hn'.trans_le hk
  let u := √(√(n/κ))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := by
    have h₁ := Real.sqrt_le_sqrt (show n/κ ≤ 1 from (div_le_one hk').2 hk)
    rw [sqrt_one] at h₁
    simpa only [sqrt_one] using Real.sqrt_le_sqrt h₁
  have he : n = |κ| * u^4 := by
    unfold u
    rw [abs_of_pos hk',show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity),
      mul_div_cancel₀ _ hk'.ne']
  have h₁ := half_arc hu hu' hn (abs_pos.mpr hk'.ne') he h.cont h.anti hf ha h.raise
  have h₂ : ‖∫ x in (0:ℝ)..π, F (x+π)‖ ≤ 30*C*u := by
    apply half_arc (F:=fun x => F (x+π)) (A:=fun x => A (x+π)) (κ:=-κ) hu hu' hn (abs_pos.mpr (neg_ne_zero.mpr hk'.ne'))
      (by rwa [abs_neg]) (h.cont.comp (continuous_id.add continuous_const))
      (h.anti.comp (continuous_id.add continuous_const)) (fun x => hf _) (fun x => ha _)
    intro x
    simpa only [sin_add_pi,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,mul_one,one_smul,Function.comp_def] using
      (h.raise (x+π)).scomp x ((hasDerivAt_id' x).add_const π)
  rw [intervalIntegral.integral_comp_add_right,zero_add,← two_mul] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.cont.intervalIntegrable 0 π)
    (h.cont.intervalIntegrable π (2*π))]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by unfold u; ring)))

theorem Mode.small (h : Mode n κ F A B) (hn : 1 ≤ n) (hk : 0 < κ)
    (hb : ∀ x, ‖B x‖ ≤ C) :
    ‖∫ x in (0:ℝ)..2*π, F x‖ ≤ 2*π*C*(κ/n) := by
  have hn' := zero_lt_one.trans_le hn
  have hu : IntervalIntegrable (fun x => (κ:ℂ)*(sin x:ℂ)*B x) volume 0 (2*π) :=
    (show Continuous (fun x => (κ:ℂ)*(sin x:ℂ)*B x) by have := h.amp; fun_prop).intervalIntegrable _ _
  have hv : IntervalIntegrable (fun x => (n:ℂ)*Complex.I*F x) volume 0 (2*π) :=
    (continuous_const.mul h.cont).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.lower x) (hu.sub hv)
  rw [intervalIntegral.integral_sub hu hv,intervalIntegral.integral_const_mul,h.close,sub_self,
    sub_eq_zero] at he
  have hi : ‖∫ x in (0:ℝ)..2*π, (κ:ℂ)*(sin x:ℂ)*B x‖ ≤ κ*C*|2*π-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
    exact mul_le_mul (mul_le_of_le_one_right hk.le (abs_sin_le_one _)) (hb x)
      (norm_nonneg _) hk.le
  rw [he,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn',
    mul_one,sub_zero,abs_of_pos (by positivity : 0 < 2*π)] at hi
  apply (mul_le_mul_iff_right₀ hn').mp
  exact hi.trans_eq (by field_simp)

def gain (n κ : ℝ) := if κ ≤ n then κ/n else √(√(n/κ))

theorem Mode.bound (h : Mode n κ F A B) (hn : 1 ≤ n) (hk : 0 < κ)
    (hf : ∀ x, ‖F x‖ ≤ C) (ha : ∀ x, ‖A x‖ ≤ C) (hb : ∀ x, ‖B x‖ ≤ C) :
    ‖∫ x in (0:ℝ)..2*π, F x‖ ≤ 60*C*gain n κ := by
  unfold gain
  split
  · have hn' := zero_lt_one.trans_le hn
    have hC := (norm_nonneg _).trans (hf 0)
    exact (h.small hn hk hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) hC) (by positivity))
  · rename_i hi
    exact h.large hn (le_of_not_ge hi) hf ha

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

