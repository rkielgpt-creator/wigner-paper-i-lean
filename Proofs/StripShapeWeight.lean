module
public import StripPhaseDef
public import StripProfileGain

@[expose] public section

/-!
From the three phase heights to a Fourier coefficient.

Rounding the optimal Hermite index to an even integer introduces a
uniformly bounded factor in the modulus of the analytic shape weight.
The argument uses only the real part of the logarithm.
-/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Wigner.Strip.Interior

variable {s : ℝ} {symm boundary : Prop}

private theorem even_near {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, Even k ∧ |(k:ℝ)-x| ≤ 1 := by
  let n := ⌊(x+1)/2⌋₊
  have hu : (n:ℝ) ≤ (x+1)/2 := Nat.floor_le (by positivity)
  have hl : (x+1)/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n+n,⟨n,rfl⟩,?_⟩
  rw [Nat.cast_add]
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

set_option maxHeartbeats 1000000 in
theorem shapeWeight_norm (P : StripProfile s symm boundary) (k : ℕ) (L : ℝ) (z : ℂ)
    (hu : 0 < ‖P.F z / (P.minRadius:ℂ)‖) :
    ‖P.shapeWeight k L z‖ =
      ‖P.F z‖ * exp (((k:ℝ)-2*exp (-2*s)*L) * log ‖P.F z / (P.minRadius:ℂ)‖) *
        exp ((P.gainPhase z).re * L) := by
  have he : ‖P.F z / (P.minRadius:ℂ)‖^k =
      exp ((k:ℝ)*log ‖P.F z / (P.minRadius:ℂ)‖) := by
    rw [exp_natCast_mul,exp_log hu]
  simp only [shapeWeight,gainPhase]
  rw [norm_mul,norm_mul,norm_pow,he,Complex.norm_exp,mul_assoc,mul_assoc,
    ← exp_add,← exp_add]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.log_re]
  congr 2
  ring

theorem shapeWeight_bounds (P : StripProfile s symm boundary) (hs : 0 < s)
    {t : ℝ} (hts : 2*t < s) (hm : ∀ z : ℂ, |z.im| ≤ 2*t → P.minRadius/2 ≤ ‖P.F z‖) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ {k : ℕ} {L : ℝ}, |(k:ℝ)-2*exp (-2*s)*L| ≤ 1 →
      ∀ z : ℂ, |z.im| ≤ 2*t →
        C * exp ((P.gainPhase z).re * L) ≤ ‖P.shapeWeight k L z‖ ∧
        ‖P.shapeWeight k L z‖ ≤ M * exp ((P.gainPhase z).re * L) := by
  obtain ⟨K,hK⟩ := P.bounded
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simpa using hs))
  have hmin := P.minRadius_pos hs
  let B := |log (1/2)| + |log ((K+1)/P.minRadius)|
  refine ⟨P.minRadius/2 * exp (-B), (K+1) * exp B, by positivity,by positivity,?_⟩
  intro k L hkl z hz
  have hlow := hm z hz
  have hhigh : ‖P.F z‖ ≤ K+1 := (hK z (hz.trans_lt hts)).trans (by linarith only)
  let u := P.F z / (P.minRadius:ℂ)
  have he : ‖u‖ = ‖P.F z‖ / P.minRadius := by
    unfold u; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hmin.le]
  have hu : 1/2 ≤ ‖u‖ := by rw [he,le_div_iff₀ hmin]; linarith only [hlow]
  have hv : ‖u‖ ≤ (K+1)/P.minRadius := by
    rw [he]; exact div_le_div_of_nonneg_right hhigh hmin.le
  have hp : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) hu
  have hlog : |log ‖u‖| ≤ B := by
    unfold B
    apply abs_le.mpr
    constructor
    · linarith only [log_le_log (by norm_num) hu,neg_le_abs (log (1/2)),
        abs_nonneg (log ((K+1)/P.minRadius))]
    · linarith only [log_le_log hp hv,le_abs_self (log ((K+1)/P.minRadius)),
        abs_nonneg (log (1/2))]
  have hd : |((k:ℝ)-2*exp (-2*s)*L) * log ‖u‖| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hkl).trans hlog
  rw [shapeWeight_norm P k L z hp]
  exact ⟨mul_le_mul_of_nonneg_right
      (mul_le_mul hlow (exp_le_exp.mpr (abs_le.mp hd).1) (exp_pos _).le (norm_nonneg _))
      (exp_pos _).le,
    mul_le_mul_of_nonneg_right
      (mul_le_mul hhigh (exp_le_exp.mpr (abs_le.mp hd).2) (exp_pos _).le (by positivity))
      (exp_pos _).le⟩


theorem shapeWeight_analytic (P : StripProfile s symm boundary) {t : ℝ}
    (hts : 2*t < s) (k : ℕ) (L : ℝ) :
    AnalyticOnNhd ℂ (P.shapeWeight k L) (angleBand (2*t)) := by
  intro z hz
  have hz' : |z.im| < s := lt_of_le_of_lt hz hts
  have hs : 0 < s := (abs_nonneg _).trans_lt hz'
  have hf := P.holomorphic.analyticOnNhd (isOpen_lt Complex.continuous_im.abs continuous_const)
    z hz'
  have hu : AnalyticAt ℂ (fun w => P.F w / (P.minRadius:ℂ)) z :=
    hf.fun_div analyticAt_const (Complex.ofReal_ne_zero.mpr (P.minRadius_pos hs).ne')
  have he : AnalyticAt ℂ (fun w => (L:ℂ)*(1-(P.F w / (P.minRadius:ℂ))^2)) z :=
    analyticAt_const.fun_mul (analyticAt_const.fun_sub (hu.fun_pow 2))
  exact (hf.fun_mul he.cexp').fun_mul (hu.fun_pow k)

theorem shapeWeight_periodic (P : StripProfile s symm boundary) (hs : 0 < s)
    (k : ℕ) (L : ℝ) : Function.Periodic (fun x : ℝ => P.shapeWeight k L x) (2*π) := by
  intro x
  simp only [shapeWeight,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
    P.periodic x (by simpa using hs)]

theorem shapeWeight_half (P : StripProfile s symm boundary) (h : symm)
    (k : ℕ) (L : ℝ) : Function.Periodic (fun x : ℝ => P.shapeWeight k L x) π := by
  intro x
  simp only [shapeWeight,Complex.ofReal_add,P.half h x]

/-- A positive phase at the middle height forces a weighted low Fourier
coefficient to grow exponentially. The index obeys the parity constraint
for half-periodic traces. -/
theorem fourierGain_of_heights (hs : 0 < s) (_hs' : s ≤ log 2 / 2)
    (P : StripProfile s symm boundary) {t : ℝ} (ht : 0 < t) (hts : 2*t < s)
    (hm : ∀ z : ℂ, |z.im| ≤ 2*t → P.minRadius/2 ≤ ‖P.F z‖)
    (h0 : ∀ x : ℝ, (P.gainPhase x).re ≤ 0)
    (h1 : ∃ x : ℝ, 0 < (P.gainPhase (x+(t:ℂ)*Complex.I)).re)
    (h2 : ∀ x : ℝ, (P.gainPhase (x+(↑(2*t):ℂ)*Complex.I)).re ≤ t/8) :
    P.FourierGain := by
  obtain ⟨C,M,hC,hM,hbounds⟩ := P.shapeWeight_bounds hs hts hm
  obtain ⟨x,hx⟩ := h1
  have hs0 : 0 < 1 - exp (-2*s) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hs]))
  let c := min (P.gainPhase (x+(t:ℂ)*Complex.I)).re ((1-exp (-2*s))/2)
  have hc : 0 < c := lt_min hx (half_pos hs0)
  have hc' : 2*c < 2*(1-exp (-2*s)) := by
    have hh : c ≤ (1-exp (-2*s))/2 := min_le_right _ _
    linarith only [hh,hs0]
  obtain ⟨A,hA,hfour⟩ := exponential_fourier_gain ht hts.le (M:=M) hc hC
  refine ⟨c,A,hc,hc',hA,?_⟩
  filter_upwards [eventually_ge_atTop 0,hfour] with L hL hL'
  obtain ⟨k,hk,hd⟩ := even_near (show 0 ≤ 2*exp (-2*s)*L by positivity)
  have hlo (y : ℝ) : ‖P.shapeWeight k L y‖ ≤ M := by
    apply (hbounds hd y (by simp; positivity)).2.trans
    apply mul_le_of_le_one_right hM.le
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (h0 y) hL)
  have hhi (y : ℝ) : ‖atHeight (P.shapeWeight k L) (2*t) y‖ ≤ M * exp (t*L/8) := by
    have hh : |((y:ℂ)+(↑(2*t):ℂ)*Complex.I).im| ≤ 2*t := by
      simp [abs_of_pos (show 0 < 2*t by positivity)]
    apply (hbounds hd _ hh).2.trans
    apply mul_le_mul_of_nonneg_left _ hM.le
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (h2 y) hL]
  have hmid : C * exp (c*L) ≤ ‖atHeight (P.shapeWeight k L) t x‖ := by
    have hh : |((x:ℂ)+(t:ℂ)*Complex.I).im| ≤ 2*t := by
      simp [abs_of_pos ht]; linarith
    apply le_trans _ (hbounds hd _ hh).1
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hL)) hC.le
  obtain ⟨j,hj,hgain,heven⟩ := hL' (P.shapeWeight k L) (P.shapeWeight_analytic hts k L)
    (P.shapeWeight_periodic hs k L) hlo hhi ⟨x,hmid⟩
  exact ⟨k,j,hk,hd,hj,fun h => heven (P.shapeWeight_half h k L),hgain⟩

#print axioms shapeWeight_norm
#print axioms shapeWeight_bounds
#print axioms shapeWeight_analytic
#print axioms fourierGain_of_heights
end Wigner.Oval.StripProfile
