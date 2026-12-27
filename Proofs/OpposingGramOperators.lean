module
public import OpposingGram

@[expose] public section

/-!
Paper I supplement §6.2. Synthesis, analysis and the integral of
weighted rank-one operators. The scalar coefficient may oscillate.
-/
noncomputable section
namespace Flandrin.OpposingGram
open MeasureTheory Real
open Flandrin.OpposingCutoff
open scoped ComplexConjugate InnerProductSpace

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  {F : ℝ → E} {H : ℝ → D} {M N : ℝ} {g : ℝ → ℂ}

theorem synthesis (hF : MemLp F 2) (hM : rows F M) (hM₀ : 0 ≤ M) (hg : MemLp g 2) :
    ‖∫ x, g x • F x‖ ≤ √M * ltwo g := by
  refine (Real.le_sqrt_of_sq_le (synthesis_sq hF hM hg)).trans ?_
  rw [Real.sqrt_mul hM₀, Real.sqrt_sq (ltwo_nonneg _)]

theorem analysis (hF : MemLp F 2) (hM : rows F M) (hM₀ : 0 ≤ M) (u : E) :
    ltwo (fun x => ⟪F x,u⟫_ℂ) ≤ √M * ‖u‖ := by
  let c (x : ℝ) := ⟪F x,u⟫_ℂ
  have hc : MemLp c 2 := hF.inner_const u
  have hv : Integrable (fun x => c x • F x) := memLp_one_iff_integrable.mp (hc.smul hF)
  have he : ⟪u, ∫ x, c x • F x⟫_ℂ = ((ltwo c ^ 2 : ℝ):ℂ) := by
    rw [← integral_inner hv,ltwo_sq,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ⟪u,c x • F x⟫_ℂ = (↑(‖c x‖ ^ 2):ℂ)
    rw [inner_smul_right, ← inner_conj_symm u (F x)]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  have h := (norm_inner_le_norm (𝕜:=ℂ) u (∫ x, c x • F x)).trans
    (mul_le_mul_of_nonneg_left (synthesis hF hM hM₀ hc) (norm_nonneg _))
  rw [he,Complex.norm_of_nonneg (sq_nonneg _),sq,← mul_assoc,mul_comm ‖u‖] at h
  rcases (ltwo_nonneg c).eq_or_lt with h₀ | h₀
  · exact h₀.ge.trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · exact le_of_mul_le_mul_right h h₀

theorem weighted_ltwo {c : ℝ → ℂ} {C : ℝ} (hg : MemLp g 2)
    (hc : AEStronglyMeasurable c) (hC : 0 ≤ C) (hb : ∀ x, ‖c x‖ ≤ C) :
    MemLp (fun x => c x * g x) 2 ∧ ltwo (fun x => c x * g x) ≤ C * ltwo g := by
  have h₁ (x : ℝ) : ‖c x * g x‖ ≤ ‖(C:ℂ) * g x‖ := by
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have h₂ := (hg.const_mul (C:ℂ)).of_le (hc.mul hg.aestronglyMeasurable) (ae_of_all _ h₁)
  refine ⟨h₂, ?_⟩
  have h₃ := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  have h₄ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine (sq_le_sq₀ (ltwo_nonneg _) (mul_nonneg hC (ltwo_nonneg _))).mp ?_
  rw [ltwo_sq,mul_pow,ltwo_sq,← integral_const_mul]
  refine integral_mono h₃ (h₄.const_mul (C^2)) fun x => ?_
  have h := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (h₁ x)
  rw [norm_mul (C:ℂ),Complex.norm_of_nonneg hC,mul_pow] at h
  exact h

theorem rank_one (hF : MemLp F 2) (hM : rows F M) (hM₀ : 0 ≤ M)
    (hH : MemLp H 2) (hN : rows H N) (hN₀ : 0 ≤ N) {c : ℝ → ℂ} {C : ℝ}
    (hc : AEStronglyMeasurable c) (hC : 0 ≤ C) (hb : ∀ x, ‖c x‖ ≤ C) (u : D) :
    ‖∫ x, (c x * ⟪H x,u⟫_ℂ) • F x‖ ≤ C * √(M*N) * ‖u‖ := by
  obtain ⟨hg,hg'⟩ := weighted_ltwo (hH.inner_const (𝕜:=ℂ) u) hc hC hb
  refine (synthesis hF hM hM₀ hg).trans ((mul_le_mul_of_nonneg_left
    (hg'.trans (mul_le_mul_of_nonneg_left (analysis hH hN hN₀ u) hC))
    (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_mul hM₀]
  exact le_of_eq (by ring)

#print axioms analysis
#print axioms rank_one
end Flandrin.OpposingGram
