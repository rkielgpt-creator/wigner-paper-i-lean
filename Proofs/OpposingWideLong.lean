module
public import OpposingWideThreshold

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell

theorem wide_long_error {R D : ℝ} {m : ℕ} {I : Finset ℤ} (k : ℤ)
    (hR : 0 < R) (hD : 0 ≤ D)
    (hI : ∀ i ∈ I, 2^wideThreshold k m ≤ R*dyadic i)
    (f : ℤ → ℝ) (hf : ∀ i ∈ I, f i ≤ D*(2+dyadic k)^m / (R*dyadic i)) :
    ∑ i ∈ I, f i ≤ D/dyadic k * 2 := by
  let N := wideThreshold k m
  have hk := dyadic_pos k
  have hL (i) (hi : i ∈ I) : 1 ≤ R / 2^N * dyadic i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact hI i hi
  apply sum_low_dyadic hL (div_nonneg hD hk.le)
  intro i hi n hn
  refine (hf i hi).trans ?_
  have hq := dyadic_pos i
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hn
  have hd : (2+dyadic k)^m*dyadic k*2^n ≤ R*dyadic i :=
    (mul_le_mul_of_nonneg_right (wide_threshold_bounds k m).2 (by positivity : 0 ≤ (2:ℝ)^n)).trans
      (by rw [mul_comm]; exact hn)
  rw [div_pow,one_pow]
  calc
    _ = (D / (dyadic k * 2^n)) * ((2+dyadic k)^m*dyadic k*2^n / (R*dyadic i)) := by
      field_simp
    _ ≤ D / (dyadic k * 2^n) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hd)
    _ = _ := by field_simp

theorem wide_width {a b : ℝ} {w : ℕ} (hb : 0 < b)
    (hw : 4*b ≤ a/2*2^w) (k : ℤ) :
    2*(b*(1+dyadic k)) ≤ a/2*2^(w+k.toNat) := by
  have he : 1+dyadic k ≤ 2*2^k.toNat := by
    linarith only [wide_scale_upper k,one_le_pow₀ (n:=k.toNat) (by norm_num : (1:ℝ) ≤ 2)]
  rw [pow_add,← mul_assoc (a/2)]
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (2:ℝ)^k.toNat)]

#print axioms wide_long_error
#print axioms wide_width
end Wigner.Opposing.Tube
