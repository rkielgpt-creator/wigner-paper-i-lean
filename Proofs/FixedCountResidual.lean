module
public import FixedCountFace
public import FixedPVFactor

@[expose] public section

/-! # The residual multiplier and its first-difference estimate -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator
open WignerPaperIFixedEuler.Augmented (rescaledCubic)
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem multiplier_continuous (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ) :
    Continuous (multiplier T E a) := by
  have hz : Continuous (WignerPaperIFixedEuler.Augmented.damping a) :=
    Z_continuous.comp (show Continuous (rows a) by unfold rows;fun_prop)
  unfold multiplier WignerPaperIFixedEuler.Augmented.phase rescaledCubic
    WignerPaperIFixedEuler.Augmented.phi WignerPaperIFixedEuler.Augmented.rowArg
  fun_prop

def linearKernel (θ y : ι → ℝ) : ℂ := ∏ i, Dirichlet.wave (θ i) (y i)

theorem linearKernel_eq (θ y : ι → ℝ) :
    linearKernel θ y = Complex.exp (↑(θ ⬝ᵥ y) * Complex.I) / ↑(∏ i, y i) := by
  simp only [linearKernel,Dirichlet.wave, Finset.prod_div_distrib, ← Complex.exp_sum,
    ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_prod, dotProduct]

theorem scalar_multiplier (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ)
    (θ y : ι → ℝ) : scalar (rescaledCubic T) a E θ y = linearKernel θ y * multiplier T E a y := by
  rw [scalar,linearKernel_eq,div_mul_eq_mul_div]
  rfl

theorem linearKernel_norm (θ y : ι → ℝ) : ‖linearKernel θ y‖ = 1/∏ i, |y i| := by
  rw [linearKernel_eq,norm_div,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_eq_abs,Finset.abs_prod]

variable [DecidableEq ι]

def processed (f : (ι → ℝ) → ℂ) (A Z : Finset ι) (y : ι → ℝ) : ℂ :=
  delta A f (mask Z y)

def residual (f : (ι → ℝ) → ℂ) (A Z : Finset ι) (θ y : ι → ℝ) : ℂ :=
  linearKernel θ y * processed f A Z y

omit [Fintype ι] in
theorem processed_continuous {f : (ι → ℝ) → ℂ} (hf : Continuous f)
    (A Z : Finset ι) : Continuous (processed f A Z) := by
  unfold processed delta
  exact continuous_finsetSum _ fun t _ => continuous_const.mul
    (hf.comp ((continuous_mask t).comp (continuous_mask Z)))

theorem processed_norm {f : (ι → ℝ) → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1)
    (A Z : Finset ι) (y : ι → ℝ) : ‖processed f A Z y‖ ≤ 2 ^ Fintype.card ι :=
  delta_norm _ hf _

theorem residual_continuousOn {f : (ι → ℝ) → ℂ} (hf : Continuous f)
    (A Z : Finset ι) (θ : ι → ℝ) {D : Set (ι → ℝ)} (hd : ∀ y ∈ D, ∀ i, y i ≠ 0) :
    ContinuousOn (residual f A Z θ) D := by
  have hl : ContinuousOn (linearKernel θ) D := by
    have he : linearKernel θ = fun y => Complex.exp (↑(θ ⬝ᵥ y) * Complex.I) / ↑(∏ i, y i) :=
      funext (linearKernel_eq θ)
    rw [he]
    exact ContinuousOn.div₀ (by fun_prop) (by fun_prop) (fun y hy => Complex.ofReal_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hd y hy i))
  exact hl.mul (processed_continuous hf A Z).continuousOn

variable {T : ι → ι → ι → ℝ} {E : ρ → ℝ} {a : ρ → ι → ℝ} {U : ι → ℝ}

theorem Normal.small_difference (h : Normal T E a U) {A : Finset ι} (Z : Finset ι)
    {j : ι} (hj : j ∈ A) {y : ι → ℝ} {R : ℝ} (hR : 1 ≤ R) (hy : ∀ k, |y k| ≤ R) :
    ‖processed (multiplier T E a) A Z y‖ ≤
      2^Fintype.card ι * (3*((Fintype.card ι:ℝ)^2*(R^2*|y j|))) := by
  refine delta_norm_le hj _ _ (by positivity) ?_
  intro t
  have hz (k : ι) := (mask_le Z y k).trans (hy k)
  have hc (k : ι) := (mask_le {j} (mask Z y) k).trans (hz k)
  have hd (i : ι) (hi : i ≠ j) : mask t (mask Z y) i = mask t (mask {j} (mask Z y)) i :=
    by simp [mask,hi]
  apply (h.multiplier_cost j hR (fun k => (mask_le t _ k).trans (hz k))
    (fun k => (mask_le t _ k).trans (hc k)) hd).trans
  have he : mask t (mask {j} (mask Z y)) j = 0 := by simp [mask]
  rw [he,sub_zero]
  gcongr 3
  exact (mask_le t _ _).trans (mask_le Z _ _)

#print axioms Normal.small_difference
end Flandrin.FixedCount.Difference
