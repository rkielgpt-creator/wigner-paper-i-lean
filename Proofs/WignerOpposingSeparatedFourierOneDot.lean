module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Fourier series on the fixed signed-root rectangle: one-dimensional
building blocks. Unit interval coordinates are a fixed affine
rescaling of the enlarged physical root rectangle. The two
integrations by parts use actual endpoint equality and derivatives. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory Filter Real
open scoped Interval

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def separatedUnitModeDot (n : ℤ) (x : ℝ) : ℂ :=
  AddCircle.fourier (T:=1) n (x : AddCircle (1:ℝ))

def separatedUnitCoeffDot (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (a:=0) (b:=1) zero_lt_one f n

def separatedFourierDenDot (n : ℤ) : ℂ :=
  -2*(Real.pi:ℂ)*Complex.I*(n:ℂ)

def separatedFourierWeightDot (n : ℤ) : ℝ :=
  if n=0 then 1 else ‖(separatedFourierDenDot n)⁻¹‖^2

theorem separatedUnitMode_norm_dot (n : ℤ) (x : ℝ) :
    ‖separatedUnitModeDot n x‖=1 := by
  unfold separatedUnitModeDot
  rw [AddCircle.fourier_apply, Circle.norm_coe]

theorem separatedUnitMode_continuous_dot (n : ℤ) :
    Continuous (separatedUnitModeDot n) :=
  (map_continuous (AddCircle.fourier (T:=1) n)).comp (AddCircle.continuous_mk' _)

theorem separatedUnitCoeff_integral_dot (f : ℝ → ℂ) (n : ℤ) :
    separatedUnitCoeffDot f n=∫ x in (0:ℝ)..1,separatedUnitModeDot (-n) x*f x := by
  unfold separatedUnitCoeffDot separatedUnitModeDot
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [AddCircle.fourier_coe_apply,sub_zero,div_one,one_smul,smul_eq_mul]

theorem separatedUnitCoeff_norm_dot {f : ℝ → ℂ} {C : ℝ}
    (hC : ∀ x∈Icc (0:ℝ) 1,‖f x‖ ≤ C) (n : ℤ) :
    ‖separatedUnitCoeffDot f n‖ ≤ C := by
  rw [separatedUnitCoeff_integral_dot]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (C:=C)
    (f:=fun x => separatedUnitModeDot (-n) x*f x)
    (by
      intro x hx
      rw [norm_mul,separatedUnitMode_norm_dot,one_mul]
      exact hC x (by simpa using uIoc_subset_uIcc hx))
  simpa using h

theorem separatedUnitCoeff_ibp_dot {f f' : ℝ → ℂ}
    (hD : ∀ x∈Icc (0:ℝ) 1,HasDerivAt f (f' x) x)
    (hI : IntervalIntegrable f' volume 0 1) (hEnd : f 1=f 0)
    {n : ℤ} (hn : n≠0) :
    separatedUnitCoeffDot f n =
      -(separatedFourierDenDot n)⁻¹*separatedUnitCoeffDot f' n := by
  have h := AddCircle.fourierCoeffOn_of_hasDerivAt (a:=0) (b:=1) zero_lt_one hn
    (fun x hx => hD x (by simpa using hx)) hI
  unfold separatedUnitCoeffDot separatedFourierDenDot
  simpa [hEnd,one_div] using h

theorem separatedFourierWeight_nonneg_dot (n : ℤ) : 0 ≤ separatedFourierWeightDot n := by
  unfold separatedFourierWeightDot
  split <;> positivity

theorem separatedFourierWeight_summable_dot :
    Summable separatedFourierWeightDot := by
  have h : Summable (fun n : ℤ => (1/(2*Real.pi)^2)*(1/(n:ℝ)^2)) :=
    ((Real.summable_one_div_int_pow (p:=2)).mpr (by norm_num)).mul_left _
  apply h.congr_cofinite
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
  unfold separatedFourierWeightDot separatedFourierDenDot
  rw [ite_eq_right hn]
  simp only [norm_inv,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast]
  norm_num
  simp only [mul_pow,inv_pow,sq_abs,mul_inv_rev]
  ring

theorem separatedUnitCoeff_decay_dot {f f' f'' : ℝ → ℂ} {C : ℝ}
    (h0 : ∀ x∈Icc (0:ℝ) 1,‖f x‖ ≤ C)
    (h2 : ∀ x∈Icc (0:ℝ) 1,‖f'' x‖ ≤ C)
    (hD : ∀ x∈Icc (0:ℝ) 1,HasDerivAt f (f' x) x)
    (hD' : ∀ x∈Icc (0:ℝ) 1,HasDerivAt f' (f'' x) x)
    (hI : IntervalIntegrable f' volume 0 1) (hI' : IntervalIntegrable f'' volume 0 1)
    (hEnd : f 1=f 0) (hEnd' : f' 1=f' 0) (n : ℤ) :
    ‖separatedUnitCoeffDot f n‖ ≤ C*separatedFourierWeightDot n := by
  by_cases hn : n=0
  · simp only [separatedFourierWeightDot,ite_eq_left hn,mul_one]
    exact separatedUnitCoeff_norm_dot h0 n
  · rw [separatedUnitCoeff_ibp_dot hD hI hEnd hn,
      separatedUnitCoeff_ibp_dot hD' hI' hEnd' hn]
    simp only [norm_mul,norm_neg,separatedFourierWeightDot,ite_eq_right hn]
    have h := separatedUnitCoeff_norm_dot h2 n
    calc
      _ ≤ ‖(separatedFourierDenDot n)⁻¹‖*
          (‖(separatedFourierDenDot n)⁻¹‖*C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

/-- Pointwise absolutely convergent expansion, obtained from Mathlib's
actual Fourier completeness rather than assuming an expansion. -/
theorem separatedUnitCoeff_expansion_dot {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) (hEnd : f 0=f 1)
    (hSum : Summable (fun n => ‖separatedUnitCoeffDot f n‖))
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    HasSum (fun n => separatedUnitCoeffDot f n*separatedUnitModeDot n x) (f x) := by
  let F : C(AddCircle (1:ℝ),ℂ) :=
    ⟨AddCircle.liftIoc 1 0 f,AddCircle.liftIoc_zero_continuous hEnd hf⟩
  have hCoeff (n : ℤ) : AddCircle.fourierCoeff F n=separatedUnitCoeffDot f n := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,separatedUnitCoeff_integral_dot]
    simp only [zero_add,div_one,one_smul,smul_eq_mul,separatedUnitModeDot]
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro y hy
    have hy' : F (y:AddCircle (1:ℝ))=f y := AddCircle.liftIoc_zero_coe_apply hy
    change (AddCircle.fourier (T:=1) (-n) (y:AddCircle (1:ℝ)))*F (y:AddCircle (1:ℝ)) = _
    rw [hy']
  have hS : Summable (AddCircle.fourierCoeff F) := by
    apply Summable.of_norm
    simpa only [hCoeff] using hSum
  have hs := AddCircle.hasSum_fourier_series_apply_of_summable hS
    (x : AddCircle (1:ℝ))
  have hf' : F (x:AddCircle (1:ℝ))=f x := AddCircle.liftIoc_zero_coe_apply hx
  simpa only [hCoeff,hf',smul_eq_mul,mul_comm,separatedUnitModeDot] using hs

set_option maxHeartbeats 1000000 in
theorem separatedFourierWeight_product_summable_dot :
    Summable (fun p : ℤ×ℤ => separatedFourierWeightDot p.1*separatedFourierWeightDot p.2) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg
    (separatedFourierWeight_nonneg_dot p.1) (separatedFourierWeight_nonneg_dot p.2))).mpr
  have hrow (n : ℤ) : Summable (fun m : ℤ => separatedFourierWeightDot n*separatedFourierWeightDot m) :=
    separatedFourierWeight_summable_dot.mul_left _
  refine ⟨hrow,?_⟩
  simp only [tsum_mul_left]
  exact separatedFourierWeight_summable_dot.mul_right _

/-- Coefficients at each z may vary, but a single product majorant
controls the sum of their suprema by a finite universal constant. -/
theorem separatedFourier_product_majorant_dot {C : ℝ} (_hC : 0 ≤ C)
    (w : ℤ×ℤ → ℝ) (hw0 : ∀ p,0 ≤ w p)
    (hw : ∀ p,w p ≤ C*(separatedFourierWeightDot p.1*separatedFourierWeightDot p.2)) :
    Summable w ∧ (∑' p,w p) ≤ C*(∑' p : ℤ×ℤ,
      separatedFourierWeightDot p.1*separatedFourierWeightDot p.2) := by
  have h := separatedFourierWeight_product_summable_dot.mul_left C
  have hwS := h.of_nonneg_of_le hw0 hw
  exact ⟨hwS,by
    rw [←tsum_mul_left]
    exact hwS.tsum_le_tsum hw h⟩

#print axioms separatedUnitMode_norm_dot
#print axioms separatedUnitMode_continuous_dot
#print axioms separatedUnitCoeff_integral_dot
#print axioms separatedUnitCoeff_norm_dot
#print axioms separatedUnitCoeff_ibp_dot
#print axioms separatedFourierWeight_nonneg_dot
#print axioms separatedFourierWeight_summable_dot
#print axioms separatedUnitCoeff_decay_dot
#print axioms separatedUnitCoeff_expansion_dot
#print axioms separatedFourierWeight_product_summable_dot
#print axioms separatedFourier_product_majorant_dot

end Wigner.Opposing.Tube
