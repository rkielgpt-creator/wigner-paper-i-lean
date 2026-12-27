module
public import OpposingLowProduct
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff
def chirp (x : ℝ) := wave (x^2)
def chirpD (x : ℝ) := (2:ℂ)*Complex.I*x*chirp x

theorem chirp_smooth : ContDiff ℝ ∞ chirp :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 2)).mul contDiff_const).cexp

theorem chirp_deriv (x : ℝ) : HasDerivAt chirp (chirpD x) x := by
  have hs := (((hasDerivAt_id' x).fun_pow 2).ofReal_comp.mul_const Complex.I).cexp
  convert hs using 1
  · rfl
  simp [chirpD,chirp,wave]; ring

theorem chirp_tail {t : ℝ} (ht : 1 ≤ t) :
    ‖∫ x in (1:ℝ)..t, chirp x‖ ≤ 2 := by
  let u := fun x : ℝ => ((x⁻¹:ℝ):ℂ)
  let v := fun x : ℝ => ((-1/x^2:ℝ):ℂ)
  have hx : ∀ x ∈ [[(1:ℝ),t]], 1 ≤ x := by
    rw [uIcc_of_le ht]
    exact fun _ hh => hh.1
  have hn (x : ℝ) (h : x ∈ [[(1:ℝ),t]]) : x ≠ 0 := (zero_lt_one.trans_le (hx x h)).ne'
  have hd : ∀ x ∈ [[(1:ℝ),t]], HasDerivAt u (v x) x :=
    fun x h => ((hasDerivAt_id' x).inv (hn x h)).ofReal_comp
  have hc : ContinuousOn (fun x : ℝ => -1/x^2) [[(1:ℝ),t]] :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x h => pow_ne_zero 2 (hn x h))
  have hv : ContinuousOn v [[(1:ℝ),t]] :=
    Complex.continuous_ofReal.comp_continuousOn hc
  have hg : Continuous chirpD :=
    ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal).mul chirp_smooth.continuous
  have h₁ : ‖∫ x in (1:ℝ)..t, v x * chirp x‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    have hh : (fun x => ‖v x * chirp x‖) = fun x => -(-1/x^2) := by
      funext x
      rw [norm_mul,chirp,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    rw [hh,intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=fun x : ℝ => x⁻¹) (fun x h => (hasDerivAt_id' x).inv (hn x h))
        hc.intervalIntegrable, inv_one]
    linarith [inv_nonneg.mpr (zero_le_one.trans ht)]
  have he : (2:ℂ)*Complex.I * (∫ x in (1:ℝ)..t, chirp x) =
      u t * chirp t - u 1 * chirp 1 - ∫ x in (1:ℝ)..t, v x * chirp x := by
    rw [← intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
      (fun x _ => chirp_deriv x) hv.intervalIntegrable (hg.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x h
    have hm := Complex.ofReal_ne_zero.mpr (hn x h)
    simp only [chirpD,u,Complex.ofReal_inv]
    field_simp
  have hu (x : ℝ) (hh : 1 ≤ x) : ‖u x * chirp x‖ ≤ 1 := by
    rw [norm_mul,chirp,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hh))]
    exact inv_le_one_of_one_le₀ hh
  have hb := norm_sub_le (u t * chirp t - u 1 * chirp 1)
    (∫ x in (1:ℝ)..t, v x * chirp x)
  rw [← he,norm_mul,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num] at hb
  linarith only [hb,norm_sub_le (u t * chirp t) (u 1 * chirp 1),hu t ht,hu 1 le_rfl,h₁]

def primitive (t : ℝ) := ∫ x in (0:ℝ)..t, chirp x

theorem primitive_pos {t : ℝ} (ht : 0 ≤ t) : ‖primitive t‖ ≤ 3 := by
  have h₁ {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : ‖primitive x‖ ≤ 1 := by
    unfold primitive
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun z _ => (norm_wave (z^2)).le)).trans ?_
    rwa [sub_zero,abs_of_nonneg hx,one_mul]
  rcases le_total t 1 with h|h
  · exact (h₁ ht h).trans (by norm_num)
  · unfold primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (chirp_smooth.continuous.intervalIntegrable 0 1)
      (chirp_smooth.continuous.intervalIntegrable 1 t)]
    exact (norm_add_le _ _).trans ((add_le_add (h₁ zero_le_one le_rfl)
      (chirp_tail h)).trans (by norm_num))

theorem primitive_bound (t : ℝ) : ‖primitive t‖ ≤ 3 := by
  rcases le_total 0 t with h|h
  · exact primitive_pos h
  · have he := intervalIntegral.integral_comp_neg (a:=0) (b:=t) chirp
    have hc : (fun x => chirp (-x)) = chirp := by funext x; simp [chirp]
    rw [hc,neg_zero] at he
    unfold primitive
    rw [he,intervalIntegral.integral_symm,norm_neg]
    exact primitive_pos (neg_nonneg.mpr h)

end Flandrin.OpposingTemporal.Stationary.Low
