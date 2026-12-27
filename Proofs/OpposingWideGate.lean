module
public import OpposingWideSetup

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)

def both (L c z Λ w : ℝ) :=
  (1-retainedCut (Λ*w/L)) * (1-retainedCut (w/(c*z)))

variable {e L c R q K z k Λ : ℝ}

theorem core_zero {w : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hw : 2*L ≤ Λ*|w|) :
    retainedCut (Λ*w/L) = 0 := by
  apply retained_cut_zero
  rw [abs_div,abs_of_pos hL,abs_mul,abs_of_nonneg hΛ,le_div_iff₀ hL]
  exact hw

theorem clip_scale (hL : 0 < L) (hc : 0 < c) (hz : 1/2 ≤ z) (w : ℝ) :
    both L c z (min Λ (4*L/c)) w = both L c z Λ w := by
  by_cases hm : Λ ≤ 4*L/c
  · rw [min_eq_left hm]
  rw [min_eq_right (le_of_not_ge hm)]
  have hz' : 0 < z := by linarith
  by_cases hw : |w| ≤ c*z
  · have hh : |w/(c*z)| ≤ 1 := by
      rw [abs_div,abs_of_pos (mul_pos hc hz'),div_le_one (by positivity)]
      exact hw
    simp [both,retained_cut_one _ hh]
  have hu : c/2 ≤ |w| := by
    linarith only [hw,mul_le_mul_of_nonneg_left hz hc.le]
  have h₀ : 0 < 4*L/c := by positivity
  have h₁ : 2*L ≤ 4*L/c*|w| :=
    (show 2*L = 4*L/c*(c/2) by field_simp; norm_num).trans_le (mul_le_mul_of_nonneg_left hu h₀.le)
  have h₂ : 2*L ≤ Λ*|w| := h₁.trans
    (mul_le_mul_of_nonneg_right (le_of_not_ge hm) (abs_nonneg _))
  unfold both
  rw [core_zero hL h₀.le h₁,core_zero hL (h₀.le.trans (le_of_not_ge hm)) h₂]

theorem Setup.far_gate (s : Setup e L c R q K)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hk : 1/2 ≤ |k|) {T : ℝ} (hT : L+1 ≤ T) :
    both L c z (R*q) (T*k-drift (shearB e) q z) = 1 := by
  have hL := zero_lt_one.trans_le s.height
  have hc := s.small
  have hT' : 0 < T := by linarith
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have hh := abs_sub_abs_le_abs_sub (T*k) (drift (shearB e) q z)
  rw [abs_mul,abs_of_pos hT'] at hh
  have hw : L/2 ≤ |T*k-drift (shearB e) q z| := by
    linarith only [hh,mul_le_mul_of_nonneg_left hk hT'.le,hT,s.drift_bound hz,s.cap]
  have h₁ : 2*L ≤ R*q*|T*k-drift (shearB e) q z| := by
    linarith only [mul_le_mul s.large hw (by positivity) (by linarith only [s.large])]
  have h₂ : 2 ≤ |(T*k-drift (shearB e) q z)/(c*z)| := by
    rw [abs_div,abs_of_pos (mul_pos hc hz'),le_div_iff₀ (by positivity)]
    linarith only [hw,s.height,s.cap,mul_le_mul_of_nonneg_left hz.2 hc.le]
  rw [both,core_zero hL (by linarith only [s.large]) h₁,retained_cut_zero _ h₂]
  norm_num

theorem Setup.gate_eq (s : Setup e L c R q K)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hk : 1/2 ≤ |k|) :
    gate e L c (key L c R q K,z,k) =
      both L c z (R*q) (K*k-drift (shearB e) q z) := by
  have hz' : 1/4 ≤ |z| := by linarith only [hz.1,le_abs_self z]
  have hL := zero_lt_one.trans_le s.height
  unfold gate shift key
  dsimp only
  rw [reciprocal_eq (by norm_num) hz',← div_eq_mul_inv,div_div]
  rw [← both,clip_scale hL s.small hz.1]
  by_cases h : K ≤ L+1
  · rw [min_eq_left h]
  rw [min_eq_right (le_of_not_ge h),s.far_gate hz hk le_rfl,s.far_gate hz hk (le_of_not_ge h)]

#print axioms core_zero
#print axioms clip_scale
#print axioms Setup.far_gate
#print axioms Setup.gate_eq
end Wigner.Opposing.Tube.Wide
