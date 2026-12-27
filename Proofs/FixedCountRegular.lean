module
public import FixedCountPlancherel
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The regular representation estimate by Fubini and Plancherel -/
noncomputable section
namespace Flandrin.FixedCount.Transfer
open MeasureTheory Filter Topology FourierTransform
open scoped ComplexInnerProductSpace Matrix

variable {E H : Type*}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cauchy–Schwarz for the pointwise inner products. -/
theorem integral_norm_inner (g f : Wave E H) :
    (∫ y, ‖⟪g y,f y⟫‖) ≤ ‖g‖ * ‖f‖ := by
  let G : Wave E ℝ := (Lp.memLp g).norm.toLp _
  let F : Wave E ℝ := (Lp.memLp f).norm.toLp _
  have hg : ∀ᵐ y, G y = ‖g y‖ := (Lp.memLp g).norm.coeFn_toLp
  have hf : ∀ᵐ y, F y = ‖f y‖ := (Lp.memLp f).norm.coeFn_toLp
  have hG : ‖G‖ ≤ ‖g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg] with y hy
    rw [hy,norm_norm]
  have hF : ‖F‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf] with y hy
    rw [hy,norm_norm]
  calc
    _ ≤ ∫ y, inner ℝ (G y) (F y) := by
      apply integral_mono_ae (L2.integrable_inner g f).norm (L2.integrable_inner G F)
      filter_upwards [hg,hf] with y hy hz
      rw [hy,hz,Real.inner_apply]
      exact norm_inner_le_norm _ _
    _ = inner ℝ G F := (L2.inner_def G F).symm
    _ ≤ ‖G‖ * ‖F‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul hG hF (norm_nonneg _) (norm_nonneg _)

variable {ι : Type*} [Fintype ι]

def frequency (r : ℝ) (t : ι → ℝ) : EuclideanSpace ℝ ι := r • WithLp.toLp 2 t

theorem continuous_frequency (r : ℝ) : Continuous (frequency (ι := ι) r) :=
  (continuous_const (y := r)).smul (PiLp.continuous_toLp 2 (fun _ : ι => ℝ))

theorem char_frequency (r : ℝ) (t : ι → ℝ) (y : EuclideanSpace ℝ ι) :
    char (frequency r t) y =
      Complex.exp (↑((((2 * Real.pi) * r) • y.ofLp) ⬝ᵥ t) * Complex.I) := by
  rw [char,frequency,real_inner_smul_left,EuclideanSpace.inner_eq_star_dotProduct,
    smul_dotProduct,smul_eq_mul,WithLp.ofLp_toLp,star_trivial,← mul_assoc (2 * Real.pi)]

def FourierBound (h : (ι → ℝ) → ℂ) (B : ℝ) : Prop :=
  ∀ ξ, ‖∫ t, h t * Complex.exp (↑(ξ ⬝ᵥ t) * Complex.I)‖ ≤ B

theorem frequency_integral {h : (ι → ℝ) → ℂ} (hh : Integrable h volume)
    {B : ℝ} (hb : FourierBound h B) (r : ℝ) {m : EuclideanSpace ℝ ι → ℂ}
    (hm : Integrable m volume) :
    ‖∫ t, h t * ∫ y, char (frequency r t) y * m y‖ ≤ B * ∫ y, ‖m y‖ := by
  let A := fun (t : ι → ℝ) (y : EuclideanSpace ℝ ι) => h t * (char (frequency r t) y * m y)
  have hc : Continuous (fun z : (ι → ℝ) × EuclideanSpace ℝ ι => char (frequency r z.1) z.2) := by
    have hfr := continuous_frequency (ι := ι) r
    unfold char
    fun_prop
  have hi : Integrable (Function.uncurry A) (volume.prod volume) := by
    have ht := hh.mul_prod hm
    apply ht.mono
    · exact hh.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hm.aestronglyMeasurable.comp_snd)
    · exact Eventually.of_forall fun z => by simp [A,Function.uncurry,norm_char]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hm.norm.const_mul B)
  refine Eventually.of_forall fun y => ?_
  simp only [A, ← mul_assoc]
  rw [integral_mul_const, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp_rw [char_frequency]
  exact hb _

variable [CompleteSpace H]

theorem regular_bound {h : (ι → ℝ) → ℂ} (hh : Integrable h volume)
    {B : ℝ} (hb : FourierBound h B) (r : ℝ) (g f : Wave (EuclideanSpace ℝ ι) H) :
    ‖∫ t, h t * ⟪g,right (frequency r t) f⟫‖ ≤ B * (‖g‖ * ‖f‖) := by
  simp_rw [inner_right]
  refine (frequency_integral hh hb r (L2.integrable_inner (𝕜 := ℂ) (𝓕 g) (𝓕 f))).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (hb 0))
  simpa only [Lp.norm_fourier_eq] using integral_norm_inner (𝓕 g) (𝓕 f)

#print axioms regular_bound
end Flandrin.FixedCount.Transfer
