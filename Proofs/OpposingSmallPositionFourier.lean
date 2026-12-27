module
public import OpposingSmallPosition

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open FixedCount Complex MeasureTheory Filter FourierTransform Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

def angularIntegral (f : 𝓢(Xspace d,ℂ)) (u : Xspace d) :=
  ∫ y : Xspace d, Complex.exp (-(∑ i, I * y i * u i)) * f y

theorem scaled_character (hR : 0 < R) (y : Xspace d) (ξ : Cart d) :
    ((-2 * π * inner ℝ (WithLp.toLp 2 y) ξ : ℝ):ℂ) * I =
      -(∑ i, I * (scalePosition d hR y i) * (scaleFrequency d hR ξ.ofLp i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,WithLp.ofLp_toLp]
  simp only [dotProduct,ofReal_sum,ofReal_mul,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  change _ = -(I * (↑(√R*y i) : ℂ) * ↑((2*π/√R)*ξ.ofLp i))
  have hn : (↑(√R) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne'
  push_cast
  field_simp

def positionFactor (d : ℕ) (hR : 0 < R) : ℝ :=
  Real.sqrt (jacSpace (scalePosition d hR)) * (jacSpace (scalePosition d hR))⁻¹

theorem scaledTest_fourier (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) (ξ : Cart d) :
    𝓕 (fun x => scaledTest hR f x) ξ =
      (positionFactor d hR:ℂ) * angularIntegral f (scaleFrequency d hR ξ.ofLp) := by
  let A := scalePosition d hR
  let u := scaleFrequency d hR ξ.ofLp
  let G := fun y : Xspace d => Complex.exp (-(∑ i, I * y i * u i)) * f y
  rw [Real.fourier_eq',← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Xspace d)).measurableEmbedding]
  calc
    _ = (Real.sqrt (jacSpace A):ℂ) * ∫ y, G (A y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [scaled_character hR]
      change Complex.exp (-(∑ i, I * (A y i) * (u i))) •
        ((Real.sqrt (jacSpace A) : ℂ)*f (A y)) = _ * G (A y)
      rw [smul_eq_mul]
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [spatial_integral,positionFactor,ofReal_mul,Complex.real_smul,mul_assoc]
      rfl

theorem positionScaler_fourier (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) :
    ∀ᵐ ξ ∂volume, (𝓕 (positionScaler d hR (f.toLp 2 volume)) : Space (Cart d)) ξ =
      (positionFactor d hR:ℂ) * angularIntegral f (scaleFrequency d hR ξ.ofLp) := by
  let g := scaledTest hR f
  rw [scaledTest_lp]
  rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero]
  filter_upwards [lp_fourier g.integrable (g.memLp 2 (by norm_num) volume)] with ξ hξ
  exact hξ.trans (scaledTest_fourier hR f ξ)

#print axioms positionScaler_fourier
end Flandrin.OpposingCutoff.Small
