module
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Actual coordinates and scalar weight of the four-dimensional opposing
shear caustic tube, supplement (6.1)–(6.2) and (6.5). -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex

def shearB (e : ℝ) : ℝ := 1 + e^2/4

def center (b τ : ℝ) : ℝ := 2 * Real.sqrt (1 + b*τ^2)

def frequency (σ τ : ℝ) : ℂ := (σ:ℂ) + (τ:ℂ)*Complex.I

def delta (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (1+s)*(1+(b:ℂ)*s)+(t:ℂ)^2/4

def denominator (e : ℝ) (s : ℂ) (t : ℝ) : ℂ := (e:ℂ)^2*s^2+(t:ℂ)^2

theorem center_sq {b τ : ℝ} (hb : 0 ≤ b) :
    center b τ ^ 2 = 4*(1+b*τ^2) := by
  unfold center
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem center_bounds {b τ : ℝ} (hb : 1 ≤ b) (hτ : 0 ≤ τ) :
    2 ≤ center b τ ∧ center b τ ≤ 2*b*(1+τ) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hs : 0 ≤ 1+b*τ^2 := by positivity
  have hsq := center_sq (τ:=τ) hb0
  have hc : 0 ≤ center b τ := by unfold center; positivity
  constructor
  · have hroot : 1 ≤ Real.sqrt (1+b*τ^2) :=
      (Real.le_sqrt zero_le_one hs).mpr
        (by nlinarith only [mul_nonneg hb0 (sq_nonneg τ)])
    unfold center
    linarith only [hroot]
  · have hp : 0 ≤ b*τ := mul_nonneg hb0 hτ
    have hx : 0 ≤ b*(b-1)*τ^2 :=
      mul_nonneg (mul_nonneg hb0 (sub_nonneg.mpr hb)) (sq_nonneg τ)
    have hsq' : 1+b*τ^2 ≤ (1+b*τ)^2 := by nlinarith only [hx,hp]
    have hroot := (Real.sqrt_le_iff.mpr ⟨by positivity,hsq'⟩)
    unfold center
    nlinarith only [hroot,hb]

theorem tube_square_error {b τ t : ℝ} (hb : 1 ≤ b) (hτ : 0 ≤ τ)
    (ht : |t-center b τ| ≤ 1/(16*b)) :
    0 < t ∧ |t^2-center b τ^2| ≤ (1+τ)/2 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨hlo,hhi⟩ := center_bounds hb hτ
  have he : 1/(16*b) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hd := abs_le.mp (ht.trans he)
  have hpos : 0 < t := by linarith only [hd.1,hlo]
  have hbt : 1 ≤ b*(1+τ) := by
    nlinarith only [hb,mul_nonneg hb0.le hτ]
  have hsum : |t+center b τ| ≤ 5*b*(1+τ) := by
    rw [abs_of_nonneg (by linarith only [hlo,hpos])]
    nlinarith only [hd.2,hhi,hbt]
  refine ⟨hpos,?_⟩
  calc
    |t^2-center b τ^2| = |t-center b τ| * |t+center b τ| := by
      rw [← abs_mul]; congr 1 <;> ring
    _ ≤ (1/(16*b))*(5*b*(1+τ)) :=
      mul_le_mul ht hsum (abs_nonneg _) (by positivity)
    _ ≤ (1+τ)/2 := by
      have heq : (1/(16*b))*(5*b*(1+τ)) = (5/16)*(1+τ) := by
        field_simp [hb0.ne'] <;> ring
      rw [heq]
      linarith

theorem delta_re (b σ τ t : ℝ) :
    (delta b (frequency σ τ) t).re =
      1+(1+b)*σ+b*σ^2-b*τ^2+t^2/4 := by
  simp [delta,frequency,pow_two,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.normSq_apply]
  <;> ring

theorem delta_im (b σ τ t : ℝ) :
    (delta b (frequency σ τ) t).im = τ*(1+b+2*b*σ) := by
  simp [delta,frequency,pow_two,Complex.mul_re,Complex.mul_im,Complex.div_im,
    Complex.normSq_apply]
  <;> ring

theorem denominator_re (e σ τ t : ℝ) :
    (denominator e (frequency σ τ) t).re = e^2*(σ^2-τ^2)+t^2 := by
  simp [denominator,frequency,pow_two,Complex.mul_re,Complex.mul_im]
  <;> ring

/-- Quantitative version of |Δ| ≍ 1+τ and the denominator away from zero.
The width may depend on epsilon exactly as in the manuscript. -/
theorem tube_scalar_bounds {e σ τ t : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hτ : 0 ≤ τ) (ht : |t-center (shearB e) τ| ≤ 1/(16*shearB e)) :
    0 < t ∧ (1+τ)^2 ≤ ‖denominator e (frequency σ τ) t‖ ∧
    (1+τ)/2 ≤ ‖delta (shearB e) (frequency σ τ) t‖ ∧
      ‖delta (shearB e) (frequency σ τ) t‖ ≤ 16*shearB e*(1+τ) := by
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨ht0,he⟩ := tube_square_error hb hτ ht
  have hc := center_sq (τ:=τ) hb0.le
  have hdiff := abs_le.mp he
  have hbdef : e^2 = 4*(b-1) := by unfold b shearB; ring
  have hτsq : 1+τ ≤ 2*(1+τ^2) := by nlinarith only [sq_nonneg (τ-1)]
  have hden : (1+τ)^2 ≤ (denominator e (frequency σ τ) t).re := by
    rw [denominator_re]
    have h0 : 0 ≤ e^2*σ^2 := by positivity
    have heq : e^2*(σ^2-τ^2)+t^2 =
        4+4*τ^2+(t^2-center b τ^2)+e^2*σ^2 := by
      linear_combination hc - hbdef*τ^2
    rw [heq]
    nlinarith only [hdiff.1,hτsq,h0,sq_nonneg (τ-1)]
  have hre : (delta b (frequency σ τ) t).re =
      2+(1+b)*σ+b*σ^2+(t^2-center b τ^2)/4 := by
    rw [delta_re]
    linarith only [hc]
  have him := delta_im b σ τ t
  have hσsq : σ^2 ≤ 1 := by
    nlinarith only [hσ',mul_nonneg hσ (sub_nonneg.mpr hσ')]
  have hbσ : b*σ ≤ b := by
    nlinarith only [mul_nonneg hb0.le (sub_nonneg.mpr hσ')]
  have hbσsq : b*σ^2 ≤ b := by
    nlinarith only [mul_nonneg hb0.le (sub_nonneg.mpr hσsq)]
  have hbt : b ≤ b*(1+τ) := by nlinarith only [mul_nonneg hb0.le hτ]
  have hOne : 1+τ ≤ b*(1+τ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+τ by positivity)]
  have hre_abs : |(delta b (frequency σ τ) t).re| ≤ 12*b*(1+τ) := by
    rw [hre,abs_le]
    constructor
    · nlinarith only [hdiff.1,hOne,hτ,
        mul_nonneg (show 0 ≤ 1+b by positivity) hσ,mul_nonneg hb0.le (sq_nonneg σ)]
    · nlinarith only [hdiff.2,hbσ,hbσsq,hσ',hbt,hOne,hb]
  have him_abs : |(delta b (frequency σ τ) t).im| ≤ 4*b*τ := by
    rw [him,abs_of_nonneg (by positivity)]
    calc
      τ*(1+b+2*b*σ) ≤ τ*(4*b) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb,hbσ]) hτ
      _ = _ := by ring
  have hdelta : (1+τ)/2 ≤ ‖delta b (frequency σ τ) t‖ := by
    by_cases hs : τ ≤ 1
    · apply le_trans _ (Complex.re_le_norm _)
      rw [hre]
      nlinarith only [hs,hdiff.1,
        mul_nonneg (show 0 ≤ 1+b by positivity) hσ,mul_nonneg hb0.le (sq_nonneg σ)]
    · apply le_trans _ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [him]
      nlinarith only [le_of_not_ge hs,mul_nonneg hτ (sub_nonneg.mpr hb),
        mul_nonneg hτ (show 0 ≤ 2*b*σ by positivity)]
  refine ⟨ht0,hden.trans (Complex.re_le_norm _),hdelta,?_⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by nlinarith only [hre_abs,him_abs,hbt,hb0])

def tubeWeight (e σ τ t R : ℝ) (j : ℕ) : ℂ :=
  (e:ℂ)*Complex.exp (frequency σ τ*(R:ℂ)) *
    (delta (shearB e) (frequency σ τ) t)^((j:ℂ)/2) /
      ((Real.pi:ℂ)*denominator e (frequency σ τ) t)

/-- The Δ power is the actual branch-independent modulus of the continued
square root, not an altered spectator term. The bound is valid for every
natural j, in particular the manuscript j=0,1,2. -/
theorem half_power_norm (z : ℂ) (j : ℕ) :
    ‖z ^ ((j:ℂ)/2)‖ = (Real.sqrt ‖z‖)^j := by
  have hs : (z ^ (1/2:ℂ))^2 = z := by
    rw [← Complex.cpow_mul_nat]
    norm_num [Complex.cpow_one]
  have hn : ‖z ^ (1/2:ℂ)‖ = Real.sqrt ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← norm_pow,hs,Real.sq_sqrt (norm_nonneg _)]
  rw [show (j:ℂ)/2 = (1/2:ℂ)*(j:ℂ) by ring,
    Complex.cpow_mul_nat,norm_pow,hn]

theorem tube_weight_bound {e σ τ t R : ℝ} {j : ℕ}
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hτ : 0 ≤ τ)
    (ht : |t-center (shearB e) τ| ≤ 1/(16*shearB e)) :
    ‖tubeWeight e σ τ t R j‖ ≤
      |e| * Real.exp (σ*R) * (Real.sqrt (16*shearB e*(1+τ)))^j /
        (Real.pi*(1+τ)^2) := by
  obtain ⟨_,hd,_,hΔ⟩ := tube_scalar_bounds hσ hσ' hτ ht
  have hpos : 0 < Real.pi*(1+τ)^2 := by positivity
  unfold tubeWeight
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,frequency,Complex.add_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,abs_of_pos Real.pi_pos,half_power_norm]
  apply div_le_div₀ (by positivity) _ hpos
    (mul_le_mul_of_nonneg_left hd Real.pi_pos.le)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hΔ) j) (by positivity)

#print axioms tube_scalar_bounds
#print axioms tube_weight_bound

end Wigner.Opposing.Tube
