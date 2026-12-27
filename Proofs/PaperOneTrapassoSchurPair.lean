module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Literal weighted kernel Schur pairing bound

Common analytic ingredient of the near- and far-cell estimates in
Trapasso, arXiv:2612.40076v1, §4. The hypotheses bound the actual
integrals of the modulus of the supplied measurable kernel in each
variable. Integrability of the complex test pairing is proved, not
assumed. The separate sharp fixed-cut Fourier bound and the geometric
stopping/pair-kernel estimates are not consequences of Schur alone.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- Integral kernel pairing with the physical test order: x is the
output variable, y the input variable. -/
def schurPairDot {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (K : α × β → ℂ)
    (u : β → ℂ) (v : α → ℂ) : ℂ :=
  ∫ z, conj (v z.1)*K z*u z.2 ∂μ.prod ν

/-- A row bound controls the product-space energy with the actual
output weight e(x). This proves product-space integrability as well
as its quantitative integral bound. -/
theorem schur_row_energy_dot {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (w : α × β → ℝ) (e : α → ℝ) (hw : Measurable w)
    (he : Measurable e) (hw0 : ∀ z,0≤w z) (he0 : ∀ x,0≤e x)
    (heI : Integrable e μ) {C : ℝ} (_hC : 0≤C)
    (hRowI : ∀ x, Integrable (fun y => w (x,y)) ν)
    (hRow : ∀ x, (∫ y,w (x,y) ∂ν)≤C) :
    Integrable (fun z => e z.1*w z) (μ.prod ν) ∧
    (∫ z,e z.1*w z ∂μ.prod ν) ≤ C*(∫ x,e x ∂μ) := by
  let F : α × β → ℝ := fun z => e z.1*w z
  have hF : Measurable F := (he.comp measurable_fst).mul hw
  have hInner (x : α) : Integrable (fun y => F (x,y)) ν :=
    (hRowI x).const_mul (e x)
  have hF0 (z : α × β) : 0≤F z := mul_nonneg (he0 z.1) (hw0 z)
  have hNorm (x : α) : (∫ y, ‖F (x,y)‖ ∂ν) =
      e x*(∫ y,w (x,y) ∂ν) := by
    calc
      _ = ∫ y,F (x,y) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => Real.norm_of_nonneg (hF0 (x,y))
      _ = _ := integral_const_mul (e x) (fun y => w (x,y))
  have hPoint (x : α) : (∫ y, ‖F (x,y)‖ ∂ν) ≤ C*e x := by
    rw [hNorm,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hRow x) (he0 x)
  have hOuter : Integrable (fun x => ∫ y,‖F (x,y)‖ ∂ν) μ := by
    apply (heI.const_mul C).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hPoint x
  have hFI : Integrable F (μ.prod ν) :=
    (integrable_prod_iff hF.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall hInner,hOuter⟩
  refine ⟨hFI,?_⟩
  change (∫ z,F z ∂μ.prod ν) ≤ _
  rw [integral_prod F hFI,← integral_const_mul]
  apply integral_mono hFI.integral_prod_left (heI.const_mul C)
  intro x
  calc
    _ = ∫ y,‖F (x,y)‖ ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => (Real.norm_of_nonneg (hF0 (x,y))).symm
    _ ≤ _ := hPoint x

/-- Column energy is the same mathematical result on the swapped
product measure, with the true input weight e(y). -/
theorem schur_column_energy_dot {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (w : α × β → ℝ) (e : β → ℝ) (hw : Measurable w)
    (he : Measurable e) (hw0 : ∀ z,0≤w z) (he0 : ∀ y,0≤e y)
    (heI : Integrable e ν) {C : ℝ} (hC : 0≤C)
    (hColI : ∀ y, Integrable (fun x => w (x,y)) μ)
    (hCol : ∀ y, (∫ x,w (x,y) ∂μ)≤C) :
    Integrable (fun z => e z.2*w z) (μ.prod ν) ∧
    (∫ z,e z.2*w z ∂μ.prod ν) ≤ C*(∫ y,e y ∂ν) := by
  have h := schur_row_energy_dot ν μ (w ∘ Prod.swap) e
    (hw.comp measurable_swap) he (fun z => hw0 z.swap) he0 heI hC hColI hCol
  let F : α × β → ℝ := fun z => e z.2*w z
  have hI : Integrable (F ∘ Prod.swap) (ν.prod μ) := h.1
  have hE : (∫ z,F z.swap ∂ν.prod μ) ≤ C*(∫ y,e y ∂ν) := h.2
  refine ⟨integrable_swap_iff.mp hI,?_⟩
  calc
    _ = ∫ z,F z.swap ∂ν.prod μ := (integral_prod_swap F).symm
    _ ≤ _ := hE

/-- True complex Schur estimate, obtained by applying scalar Cauchy–
Schwarz on the product to sqrt(|K|)*|v| and sqrt(|K|)*|u|. The constants
may be different, including zero. Measurability of the supplied test
representatives, their squared norms, and slice integrability are the
only analytic hypotheses; the pairing itself is absolutely integrable. -/
theorem schur_pair_bound_dot {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α × β → ℂ) (u : β → ℂ) (v : α → ℂ)
    (hK : Measurable K) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun y => ‖u y‖^2) ν)
    (hvI : Integrable (fun x => ‖v x‖^2) μ)
    {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hRowI : ∀ x, Integrable (fun y => ‖K (x,y)‖) ν)
    (hColI : ∀ y, Integrable (fun x => ‖K (x,y)‖) μ)
    (hRow : ∀ x,(∫ y,‖K (x,y)‖ ∂ν)≤R)
    (hCol : ∀ y,(∫ x,‖K (x,y)‖ ∂μ)≤C) :
    Integrable (fun z => conj (v z.1)*K z*u z.2) (μ.prod ν) ∧
    ‖schurPairDot μ ν K u v‖ ≤
      Real.sqrt (R*(∫ x,‖v x‖^2 ∂μ))*Real.sqrt (C*(∫ y,‖u y‖^2 ∂ν)) := by
  let w : α × β → ℝ := fun z => ‖K z‖
  let A : α × β → ℝ := fun z => Real.sqrt (w z)*‖v z.1‖
  let B : α × β → ℝ := fun z => Real.sqrt (w z)*‖u z.2‖
  let F : α × β → ℂ := fun z => conj (v z.1)*K z*u z.2
  have hA0 (z : α × β) : 0≤A z := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hB0 (z : α × β) : 0≤B z := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hAM : Measurable A :=
    (Real.continuous_sqrt.measurable.comp hK.norm).mul (hv.norm.comp measurable_fst)
  have hBM : Measurable B :=
    (Real.continuous_sqrt.measurable.comp hK.norm).mul (hu.norm.comp measurable_snd)
  have hFM : Measurable F :=
    ((Complex.continuous_conj.measurable.comp (hv.comp measurable_fst)).mul hK).mul
      (hu.comp measurable_snd)
  have hAeq : (fun z => A z^2) = fun z => ‖v z.1‖^2*w z := by
    funext z
    dsimp [A,w]
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),mul_comm]
  have hBeq : (fun z => B z^2) = fun z => ‖u z.2‖^2*w z := by
    funext z
    dsimp [B,w]
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _),mul_comm]
  have hAE := schur_row_energy_dot μ ν w (fun x => ‖v x‖^2) hK.norm
    (hv.norm.pow_const 2) (fun _ => norm_nonneg _) (fun _ => sq_nonneg _) hvI
    hR hRowI hRow
  have hBE := schur_column_energy_dot μ ν w (fun y => ‖u y‖^2) hK.norm
    (hu.norm.pow_const 2) (fun _ => norm_nonneg _) (fun _ => sq_nonneg _) huI
    hC hColI hCol
  have hAL : MemLp A 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hAM.aestronglyMeasurable).2 (hAeq.symm ▸ hAE.1)
  have hBL : MemLp B 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hBM.aestronglyMeasurable).2 (hBeq.symm ▸ hBE.1)
  have hABnorm (z : α × β) : ‖F z‖=A z*B z := by
    simp only [F,A,B,w,norm_mul,Complex.norm_conj]
    calc
      _ = (Real.sqrt ‖K z‖)^2*‖v z.1‖*‖u z.2‖ := by
        rw [Real.sq_sqrt (norm_nonneg _)]; ring
      _ = _ := by ring
  have hFI : Integrable F (μ.prod ν) :=
    (hAL.integrable_mul hBL).mono' hFM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hABnorm z).le)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ:=μ.prod ν) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hA0) (Filter.Eventually.of_forall hB0)
    (by simpa only [ENNReal.ofReal_ofNat] using hAL)
    (by simpa only [ENNReal.ofReal_ofNat] using hBL)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at hCS
  have hAE' : (∫ z,A z^2 ∂μ.prod ν) ≤ R*(∫ x,‖v x‖^2 ∂μ) := by
    rw [hAeq]
    exact hAE.2
  have hBE' : (∫ z,B z^2 ∂μ.prod ν) ≤ C*(∫ y,‖u y‖^2 ∂ν) := by
    rw [hBeq]
    exact hBE.2
  refine ⟨hFI,?_⟩
  change ‖∫ z,F z ∂μ.prod ν‖≤_
  calc
    _ ≤ ∫ z,‖F z‖ ∂μ.prod ν := norm_integral_le_integral_norm F
    _ = ∫ z,A z*B z ∂μ.prod ν := integral_congr_ae (Filter.Eventually.of_forall hABnorm)
    _ ≤ Real.sqrt (∫ z,A z^2 ∂μ.prod ν)*Real.sqrt (∫ z,B z^2 ∂μ.prod ν) := hCS
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hAE') (Real.sqrt_le_sqrt hBE')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Bounded kernels between actual finite measure source and target
sets. Applied to the two doubled midpoint cells the error constant
300/s times their measure 2s gives the uniform block constant 600.
Both the integrability and the estimate are genuine. -/
theorem bounded_finite_kernel_pair_dot {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : α × β → ℂ) (u : β → ℂ) (v : α → ℂ)
    (hK : Measurable K) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun y => ‖u y‖^2) ν)
    (hvI : Integrable (fun x => ‖v x‖^2) μ)
    {M : ℝ} (hM : 0≤M) (hKcap : ∀ z,‖K z‖≤M) :
    Integrable (fun z => conj (v z.1)*K z*u z.2) (μ.prod ν) ∧
    ‖schurPairDot μ ν K u v‖ ≤
      Real.sqrt ((ν.real univ*M)*(∫ x,‖v x‖^2 ∂μ))*
        Real.sqrt ((μ.real univ*M)*(∫ y,‖u y‖^2 ∂ν)) := by
  have hRowI (x : α) : Integrable (fun y => ‖K (x,y)‖) ν :=
    (integrable_const M).mono' (hK.norm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hKcap (x,y))
  have hColI (y : β) : Integrable (fun x => ‖K (x,y)‖) μ :=
    (integrable_const M).mono' (hK.norm.comp measurable_prodMk_right).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hKcap (x,y))
  have hRow (x : α) : (∫ y,‖K (x,y)‖ ∂ν)≤ν.real univ*M := by
    calc
      _ ≤ ∫ _y : β,M ∂ν := integral_mono (hRowI x) (integrable_const M) (fun y => hKcap (x,y))
      _ = _ := by rw [integral_const,smul_eq_mul]
  have hCol (y : β) : (∫ x,‖K (x,y)‖ ∂μ)≤μ.real univ*M := by
    calc
      _ ≤ ∫ _x : α,M ∂μ := integral_mono (hColI y) (integrable_const M) (fun x => hKcap (x,y))
      _ = _ := by rw [integral_const,smul_eq_mul]
  exact schur_pair_bound_dot μ ν K u v hK hu hv huI hvI
    (mul_nonneg measureReal_nonneg hM) (mul_nonneg measureReal_nonneg hM)
    hRowI hColI hRow hCol

#print axioms schur_row_energy_dot
#print axioms schur_column_energy_dot
#print axioms schur_pair_bound_dot
#print axioms bounded_finite_kernel_pair_dot
end Wigner.PaperOneTrapasso
