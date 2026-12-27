module
public import OpposingWideKernel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open scoped Real

theorem wide_decay_lp : MemLp wideDecay 2 := by
  have he : Integrable wideDecay := by
    have hd : (Module.finrank ℝ Four : ℝ) < (6:ℝ) := by simp [Four]; norm_num
    have hi := integrable_rpow_neg_one_add_norm_sq (μ:=volume) hd
    unfold wideDecay
    simpa only [show -(6:ℝ)/2 = -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by positivity : 0 ≤ 1+‖(_ : Four)‖^2),Real.rpow_natCast] using hi
  apply (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
  refine he.mono' (Measurable.aestronglyMeasurable (by unfold wideDecay; fun_prop)) ?_
  filter_upwards with x
  have hp := wideDecay_pos x
  have hu : wideDecay x ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_pos hp,sq]
  exact mul_le_of_le_one_left hp.le hu

def wideDecayNorm : ℝ := ‖wide_decay_lp.toLp wideDecay‖

theorem wide_decay_weight (f : Space Four) :
    Integrable (fun x => ‖f x‖ * wideDecay x) ∧
    (∫ x, ‖f x‖ * wideDecay x) ≤ wideDecayNorm*‖f‖ := by
  let g := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  let u := wide_decay_lp.toLp wideDecay
  have hg : (g : Four → ℝ) =ᵐ[volume] (fun x => ‖f x‖) := (Lp.memLp f).norm.coeFn_toLp
  have hu : (u : Four → ℝ) =ᵐ[volume] wideDecay := wide_decay_lp.coeFn_toLp
  have hn : ‖g‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg] with x hx
    rw [hx,norm_norm]
  have he : inner ℝ u g = ∫ x, ‖f x‖ * wideDecay x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg,hu] with x hx hy
    simp [hx,hy,mul_comm]
  exact ⟨(Lp.memLp f).norm.integrable_mul wide_decay_lp,
    he.ge.trans ((real_inner_le_norm u g).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))⟩

#print axioms wide_decay_lp
#print axioms wide_decay_weight
end Wigner.Opposing.Tube
