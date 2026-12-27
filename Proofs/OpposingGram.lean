module
public import OpposingCutoffPair
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Paper I supplement §6.2 and §6.4. Schur's argument for a continuous
index set, in a complex Hilbert space. No discrete sampling is used.
A square-integrable family and an L¹ row bound for the absolute Gram
kernel give the sharp square-root estimate for synthesis and analysis.
-/
noncomputable section
namespace Flandrin.OpposingGram
open MeasureTheory Real
open Flandrin.OpposingCutoff
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Uniform L¹ control of every row of the absolute Gram kernel. -/
def rows (F : ℝ → E) (M : ℝ) : Prop :=
  ∀ x, Integrable (fun y => ‖⟪F x, F y⟫_ℂ‖) ∧ (∫ y, ‖⟪F x, F y⟫_ℂ‖) ≤ M

def weight (F : ℝ → E) (g : ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖g p.1‖^2 * ‖⟪F p.1,F p.2⟫_ℂ‖

variable {F : ℝ → E} {M : ℝ} {g : ℝ → ℂ}

omit [CompleteSpace E] in
theorem weight_integrable (hF : MemLp F 2) (hM : rows F M) (hg : MemLp g 2) :
    Integrable (weight F g) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (weight F g) (volume.prod volume) := by
    unfold weight
    simp only [sq]
    exact (hg.aestronglyMeasurable.comp_fst.norm.mul hg.aestronglyMeasurable.comp_fst.norm).mul
      (hF.aestronglyMeasurable.comp_fst.inner hF.aestronglyMeasurable.comp_snd).norm
  have hp (x : ℝ) : Integrable (fun y => weight F g (x,y)) :=
    (hM x).1.const_mul (‖g x‖^2)
  apply (integrable_prod_iff hm).mpr
  refine ⟨ae_of_all _ hp, ?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (hi.mul_const M).mono' hm.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  simp only [weight,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)),
    integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM x).2 (sq_nonneg _)

omit [CompleteSpace E] in
theorem weight_bound (hF : MemLp F 2) (hM : rows F M) (hg : MemLp g 2) :
    (∫ p, weight F g p ∂(volume.prod volume)) ≤ M * (ltwo g)^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hw := weight_integrable hF hM hg
  rw [integral_prod _ hw,ltwo_sq,mul_comm M, ← integral_mul_const]
  refine integral_mono hw.integral_prod_left (hi.mul_const M) fun x => ?_
  simp only [weight,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM x).2 (sq_nonneg _)

theorem gram_identity {v : ℝ → E} (hv : Integrable v) :
    (∫ p : ℝ × ℝ, ⟪v p.1,v p.2⟫_ℂ ∂(volume.prod volume)) =
      ((‖∫ x, v x‖^2 : ℝ) : ℂ) := by
  have hi : Integrable (fun p : ℝ × ℝ => ⟪v p.1,v p.2⟫_ℂ) (volume.prod volume) :=
    (hv.norm.mul_prod hv.norm).mono'
      (hv.aestronglyMeasurable.comp_fst.inner hv.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun p => norm_inner_le_norm _ _)
  rw [integral_prod _ hi]
  simp only [integral_inner hv]
  calc
    _ = ∫ x, conj ⟪∫ y, v y,v x⟫_ℂ := by simp only [inner_conj_symm]
    _ = _ := by
      rw [integral_conj,integral_inner hv,inner_self_eq_norm_sq_to_K]
      simp

omit [CompleteSpace E] in
theorem gram_weight_le (F : ℝ → E) (g : ℝ → ℂ) (p : ℝ × ℝ) :
    ‖⟪(g • F) p.1,(g • F) p.2⟫_ℂ‖ ≤ (weight F g p + weight F g p.swap) / 2 := by
  change ‖⟪g p.1 • F p.1,g p.2 • F p.2⟫_ℂ‖ ≤ _
  simp only [inner_smul_left,inner_smul_right,norm_mul,Complex.norm_conj,
    weight,Prod.fst_swap,Prod.snd_swap]
  rw [norm_inner_symm (F p.2) (F p.1)]
  have he : 2 * ‖g p.1‖ * ‖g p.2‖ ≤ ‖g p.1‖^2 + ‖g p.2‖^2 := by
    nlinarith [sq_nonneg (‖g p.1‖ - ‖g p.2‖)]
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg ⟪F p.1,F p.2⟫_ℂ)]

theorem synthesis_sq (hF : MemLp F 2) (hM : rows F M) (hg : MemLp g 2) :
    ‖∫ x, g x • F x‖^2 ≤ M * (ltwo g)^2 := by
  have hv : Integrable (g • F) := memLp_one_iff_integrable.mp (hg.smul hF)
  have hw := weight_integrable hF hM hg
  have hm : Integrable (fun p => (weight F g p + weight F g p.swap)/2) (volume.prod volume) :=
    (hw.add hw.swap).div_const 2
  have he : (∫ p, (weight F g p + weight F g p.swap)/2 ∂(volume.prod volume)) =
      ∫ p, weight F g p ∂(volume.prod volume) := by
    rw [integral_div,integral_add (g:=fun p : ℝ × ℝ => weight F g p.swap) hw hw.swap,integral_prod_swap]
    ring
  have h := norm_integral_le_of_norm_le hm (ae_of_all _ (gram_weight_le F g))
  rw [he,gram_identity hv,Complex.norm_of_nonneg (sq_nonneg _)] at h
  exact h.trans (weight_bound hF hM hg)

#print axioms gram_identity
#print axioms synthesis_sq
end Flandrin.OpposingGram
