module
public import FixedCountKernel
public import WignerN
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-! Fourier inversion for an arbitrary Schwartz pair in the flat block
of Supplement §1. The angular frequency in wignerN is converted to the
cycles convention of Mathlib. The Jacobian cancels exactly. -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Topology SchwartzMap FourierTransform Complex Matrix
open scoped SchwartzMap ComplexConjugate

variable {n : ℕ}
abbrev FlatEuclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def lagSide (f : 𝓢(Vec n,ℂ)) (q : Vec n) (a : ℝ) (ha : a ≠ 0) :
    𝓢(FlatEuclidean n,ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
    (compCLMOfContinuousLinearEquiv ℂ (LinearEquiv.smulOfNeZero ℝ (Vec n) a ha).toContinuousLinearEquiv
      (compSubConstCLM ℂ (-q) f))

private theorem lagSide_apply (f : 𝓢(Vec n,ℂ)) (q : Vec n) (a : ℝ) (ha : a ≠ 0)
    (u : FlatEuclidean n) : lagSide f q a ha u = f (q + a • u.ofLp) := by
  change f (a • u.ofLp - -q) = _
  rw [sub_neg_eq_add,add_comm]

/-- The lag profile at each point is Schwartz in the full vector lag. -/
def flatLag (f g : 𝓢(Vec n,ℂ)) (q : Vec n) : 𝓢(FlatEuclidean n,ℂ) :=
  smulLeftCLM ℂ (lagSide f q (1/2) (by norm_num))
    (postcompCLM Complex.conjCLE.toContinuousLinearMap (lagSide g q (-(1/2)) (by norm_num)))

theorem flatLag_apply (f g : 𝓢(Vec n,ℂ)) (q : Vec n) (u : FlatEuclidean n) :
    flatLag f g q u =
      f (q + (1/2:ℝ) • u.ofLp) * conj (g (q - (1/2:ℝ) • u.ofLp)) := by
  unfold flatLag
  rw [smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _)]
  change lagSide f q (1/2) _ u * conj (lagSide g q (-(1/2)) _ u) = _
  rw [lagSide_apply,lagSide_apply, neg_smul, ← sub_eq_add_neg]

private theorem angular_character (u p : Vec n) :
    (∑ i, -(I*(u i)*(p i))) =
      ↑(-2 * Real.pi * inner ℝ (WithLp.toLp 2 u)
        ((2*Real.pi)⁻¹ • WithLp.toLp 2 p)) * I := by
  rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  rw [← mul_assoc,neg_mul,neg_mul, mul_inv_cancel₀ (by positivity)]
  simp only [one_mul, dotProduct, ofReal_neg, ofReal_sum, ofReal_mul,
    ← Finset.sum_neg_distrib,neg_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wignerN_eq_flatFourier (f g : 𝓢(Vec n,ℂ)) (q p : Vec n) :
    wignerN f g q p =
      (1/(2*(Real.pi:ℂ)))^n * 𝓕 (flatLag f g q) ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) := by
  rw [wignerN, SchwartzMap.fourier_coe, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec n)).measurableEmbedding]
  apply congrArg (fun z : ℂ => (1/(2*(Real.pi:ℂ)))^n * z)
  apply integral_congr_ae
  filter_upwards with u
  rw [angular_character,flatLag_apply,WithLp.ofLp_toLp, smul_eq_mul, mul_assoc]
  have hp : (fun i => q i + u i/2) = q + (1/2:ℝ) • u := by ext; simp; ring
  have hm : (fun i => q i - u i/2) = q - (1/2:ℝ) • u := by ext; simp; ring
  rw [hp,hm]

/-- Fourier inversion at a negative lag. This fixes the sign and all
powers of 2π, including in dimension zero. -/
theorem wignerN_lag_inversion (f g : 𝓢(Vec n,ℂ)) (q v : Vec n) :
    (∫ p : Vec n, exp (-↑(v ⬝ᵥ p) * I) * wignerN f g q p) =
      f (q - (1/2:ℝ) • v) * conj (g (q + (1/2:ℝ) • v)) := by
  let u : FlatEuclidean n := WithLp.toLp 2 (-v)
  let H := flatLag f g q
  let F : FlatEuclidean n → ℂ := fun y =>
    exp (↑(2 * Real.pi * inner ℝ y u) * I) * 𝓕 H y
  have hInv : (∫ y, F y) = H u := by
    have hi : 𝓕⁻ (𝓕 H : 𝓢(FlatEuclidean n,ℂ)) = H := FourierTransform.fourierInv_fourier_eq H
    have h := congrArg (fun φ : 𝓢(FlatEuclidean n,ℂ) => φ u) hi
    change 𝓕⁻ (𝓕 H) u = H u at h
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
    exact h
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume F
    (show 0 ≤ (2*Real.pi:ℝ) by positivity)
  rw [finrank_euclideanSpace_fin,hInv,Complex.real_smul,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Vec n)).measurableEmbedding] at hscale
  have hp (p : Vec n) :
      2*Real.pi * inner ℝ ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) u = -(v ⬝ᵥ p) := by
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact neg_dotProduct _ _
  have hphase (p : Vec n) :
      exp (-↑(v ⬝ᵥ p) * I) * wignerN f g q p =
      (1/(2*(Real.pi:ℂ)))^n * F ((2*Real.pi)⁻¹ • WithLp.toLp 2 p) := by
    unfold F
    rw [hp, ofReal_neg, wignerN_eq_flatFourier, mul_left_comm]
  simp_rw [hphase]
  rw [integral_const_mul, hscale, ← mul_assoc, ofReal_pow, ofReal_mul, ofReal_ofNat,
    ← mul_pow, one_div, inv_mul_cancel₀ (by exact_mod_cast
      (show 2*Real.pi ≠ 0 by positivity)), one_pow, one_mul]
  unfold H
  rw [flatLag_apply]
  simp [u, smul_neg, sub_eq_add_neg]

#print axioms wignerN_eq_flatFourier
#print axioms wignerN_lag_inversion
end Flandrin.FixedCount
