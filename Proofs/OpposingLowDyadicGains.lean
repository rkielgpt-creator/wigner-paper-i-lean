module
public import OpposingLowBlockFamily

@[expose] public section

/-! The two summable gains in §6.8 for η ≥ Kρ. The first estimate
covers the whole bounded middle interval as well as the short tail. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell

variable {a b K C : ℝ} {s : Params} {A : Params → ℕ → Operator ℝ}

def detuneWeight (x : ℝ) := √x/(1+x)

theorem detuneWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ detuneWeight x :=
  div_nonneg (sqrt_nonneg _) (by positivity)

theorem detuneWeight_le_one {x : ℝ} (hx : 0 ≤ x) : detuneWeight x ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < 1+x)).mpr
  rw [one_mul]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem LargeDetuning.short_rate (h : LargeDetuning K s) (ht : s.eta ≤ s.q/64) :
    fastRate 1 s ≤ s.rho/s.eta * √(s.eta/s.q) := by
  have hq := h.q
  have he := h.eta
  have hr := h.rho
  have hl : 0 < s.lambda := mul_pos (zero_lt_one.trans_le h.R) hq
  have hid : fastRate 1 s = s.rho/s.eta * √(s.eta/s.q) *
      detuneWeight (s.lambda*s.eta*s.q) := by
    rw [fastRate,pow_one,nonresRateDot,lowNonresScaleDot,max_eq_left (by linarith),
      detuneWeight,Real.sqrt_div he.le,Real.sqrt_mul (mul_nonneg hl.le he.le),
      Real.sqrt_mul hl.le]
    have hsq := Real.sq_sqrt he.le
    have hsq' : 0 < √s.q := sqrt_pos.mpr hq
    field_simp
    nlinarith only [hsq]
  rw [hid]
  exact mul_le_of_le_one_right (by positivity) (detuneWeight_le_one (by positivity))

theorem LargeDetuning.long_rate (h : LargeDetuning K s) (ht : 32*s.q ≤ s.eta) :
    fastRate 1 s = s.rho/s.eta * detuneWeight (s.lambda*s.eta^2) := by
  have hq := h.q
  have he := h.eta
  have hl : 0 < s.lambda := mul_pos (zero_lt_one.trans_le h.R) hq
  rw [fastRate,pow_one,nonresRateDot,lowNonresScaleDot,max_eq_right (by linarith),
    detuneWeight,Real.sqrt_mul hl.le,Real.sqrt_sq he.le]
  field_simp

theorem EnergyBlocks.ratio_bound (h : EnergyBlocks a b K C A)
    (hs : LargeDetuning K s) (n : ℕ) :
    ‖A s n‖ ≤ C * (s.rho/s.eta) * (8*√(s.eta/s.q)) := by
  have hc := h.bound
  have hq := hs.q
  have he := hs.eta
  have hr := hs.rho
  rcases le_total s.q (64*s.eta) with ht|ht
  · refine (h.middle s hs n ht).trans (le_mul_of_one_le_right (by positivity) ?_)
    have ht' : (1:ℝ)/64 ≤ s.eta/s.q := (le_div_iff₀ hq).mpr (by linarith)
    have hv : (1:ℝ)/8 ≤ √(s.eta/s.q) := by
      apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
      linarith
    linarith
  · have ht' : s.eta ≤ s.q/64 := by linarith
    refine (h.tail s hs n (Or.inl ht')).trans ?_
    rw [mul_assoc]
    gcongr
    exact (hs.short_rate ht').trans (by gcongr; exact le_mul_of_one_le_left (by positivity) (by norm_num))

theorem EnergyBlocks.detuning_bound (h : EnergyBlocks a b K C A)
    (hs : LargeDetuning K s) (n : ℕ) (ht : 32*s.q ≤ s.eta) :
    ‖A s n‖ ≤ C * (s.rho/s.eta) * detuneWeight (s.lambda*s.eta^2) := by
  rw [mul_assoc,← hs.long_rate ht]
  exact h.tail s hs n (Or.inr ht)

end Flandrin.OpposingTemporal.Stationary.Low
