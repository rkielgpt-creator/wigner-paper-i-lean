module
public import FixedCountSmallColumns
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! # Exact Jacobian cancellation for the signed product kernel -/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open MeasureTheory Set Matrix WignerPaperIFixedEuler.Augmented
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

def tensorScale (s : ι → ℝ) (T : ι → ι → ι → ℝ) (i j k : ι) : ℝ :=
  s i * s j * s k * T i j k

def rowScale (s : ι → ℝ) (a : ρ → ι → ℝ) (r : ρ) : ι → ℝ := s * a r

theorem cubic_scale (s : ι → ℝ) (T : ι → ι → ι → ℝ) (t : ι → ℝ) :
    rescaledCubic T (s*t) = rescaledCubic (tensorScale s T) t := by
  unfold rescaledCubic tensorScale
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.mul_apply]
  ring

theorem dot_scale (s θ t : ι → ℝ) : θ ⬝ᵥ (s*t) = (s*θ) ⬝ᵥ t := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]
  ring

omit [Fintype ρ] in
theorem rows_scale (s : ι → ℝ) (a : ρ → ι → ℝ) (t : ι → ℝ) :
    rows a (s*t) = rows (rowScale s a) t :=
  funext fun _ => dot_scale _ _ _

theorem scalar_scale (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (a : ρ → ι → ℝ) (θ t : ι → ℝ) :
    (∏ i, s i) • scalar (rescaledCubic T) a energy θ (s*t) =
    scalar (rescaledCubic (tensorScale s T)) (rowScale s a) energy (s*θ) t := by
  have hp : (↑(∏ i, s i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (hs i).ne'))
  simp only [scalar, dot_scale, rows_scale, cubic_scale, Pi.mul_apply,Finset.prod_mul_distrib,
    Complex.real_smul,Complex.ofReal_mul]
  rw [← mul_div_assoc,mul_div_mul_left _ _ hp]

omit [Fintype ι] in
theorem column_scale (s : ι → ℝ) (a : ρ → ι → ℝ) (j : ι) :
    columnSq (rowScale s a) j = s j^2 * columnSq a j := by
  simp only [columnSq,rowScale,Pi.mul_apply,mul_pow,Finset.mul_sum]

omit [Fintype ι] in
theorem weight_scale (s : ι → ℝ) (T : ι → ι → ι → ℝ) (energy : ρ → ℝ)
    (a : ρ → ι → ℝ) (j : ι) :
    cubicWeight energy (rowScale s a) (tensorScale s T j j j) j =
      s j^3 * cubicWeight energy a (T j j j) j := by
  simp only [cubicWeight,rowScale,tensorScale,Pi.mul_apply,mul_pow,mul_add,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

theorem integral_scale {D : Set (ι → ℝ)} (hD : MeasurableSet D)
    (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (a : ρ → ι → ℝ) (θ : ι → ℝ) :
    (∫ t in (fun x => s*x) '' D, scalar (rescaledCubic T) a energy θ t) =
    ∫ t in D, scalar (rescaledCubic (tensorScale s T)) (rowScale s a) energy (s*θ) t := by
  classical
  let A : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.diagonal s).mulVecLin.toContinuousLinearMap
  have ha : (fun x => s*x) = ⇑A := by
    funext x i
    exact (Matrix.mulVec_diagonal s x i).symm
  have hd : A.det = ∏ i, s i := by
    change LinearMap.det (Matrix.diagonal s).mulVecLin = _
    rw [Matrix.det_mulVecLin,Matrix.det_diagonal]
  have hi : InjOn A D := by
    rw [← ha]
    intro x _ y _ hxy
    exact funext fun i => mul_left_cancel₀ (hs i).ne' (congrFun hxy i)
  rw [ha,integral_image_eq_integral_abs_det_fderiv_smul (f' := fun _ => A) volume hD
    (fun _ _ => A.hasFDerivAt.hasFDerivWithinAt) hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [hd,abs_of_pos (Finset.prod_pos (fun i _ => hs i)),← ha]
  exact scalar_scale s hs T energy a θ x

omit [Fintype ι] in
theorem box_scale (s : ι → ℝ) (hs : ∀ i, 0 < s i) (l u : ι → ℝ) :
    Icc l u = (fun x => s*x) '' Icc (l/s) (u/s) := by
  ext x
  constructor
  · intro hx
    exact ⟨x/s,⟨fun i => div_le_div_of_nonneg_right (hx.1 i) (hs i).le,
      fun i => div_le_div_of_nonneg_right (hx.2 i) (hs i).le⟩,
      funext fun i => mul_div_cancel₀ _ (hs i).ne'⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨fun i => (div_le_iff₀' (hs i)).mp (ht.1 i),fun i => (le_div_iff₀' (hs i)).mp (ht.2 i)⟩

#print axioms integral_scale
end Flandrin.FixedCount.Oscillator
