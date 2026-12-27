module
public import WeylDefs

@[expose] public section

/-!
# Parseval for the matrix of a square-integrable kernel

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's WaveSpace.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory
open scoped ComplexConjugate ENNReal NNReal

private lemma wave_mass {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [Lp.eNorm_toLp]
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable

private lemma slice_parseval (e : HilbertBasis ℕ ℂ WaveSpace) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) :
    (∑' i, ‖∫ y, f y * e i y‖ₑ ^ 2) = ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have h (i : ℕ) : (∫ y, f y * e i y) = inner ℂ (hf.star.toLp _) (e i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.star.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
    simp
  calc
    _ = ∑' i, ‖inner ℂ (e i) (hf.star.toLp _)‖ₑ ^ 2 := by
      refine tsum_congr fun i => ?_
      rw [h, eNorm_eq_iff_norm_eq.mpr (norm_inner_symm (𝕜 := ℂ) (hf.star.toLp _) (e i))]
    _ = _ := by
      rw [e.tsum_eNorm_inner_sq, wave_mass]
      apply lintegral_congr
      intro y
      rw [Pi.star_apply, eNorm_eq_iff_norm_eq.mpr (norm_star (f y))]

private lemma kernel_pair_integrable {K : ℝ × ℝ → ℂ} (hm : MemLp K 2 volume)
    (f g : WaveSpace) :
    Integrable (fun z : ℝ × ℝ => K z * (f z.2 * conj (g z.1))) := by
  have hf := Lp.memLp f
  have hg := Lp.memLp g
  refine hm.integrable_mul (g := fun z : ℝ × ℝ => f z.2 * conj (g z.1)) (q := 2) ?_
  apply (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable.comp_snd.mul hg.star.aestronglyMeasurable.comp_fst)).mpr
  have hi := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).mul_prod
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  simpa only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, mul_comm] using hi

private def kernelColumn (K : ℝ × ℝ → ℂ) (f : WaveSpace) (x : ℝ) :=
  ∫ y : ℝ, K (x, y) * f y

private lemma kernelColumn_meas {K : ℝ × ℝ → ℂ} (hm : MemLp K 2 volume) (f : WaveSpace) :
    AEStronglyMeasurable (kernelColumn K f) volume :=
  (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'

private lemma kernelColumn_parseval {K : ℝ × ℝ → ℂ} (hm : MemLp K 2 volume)
    (e : HilbertBasis ℕ ℂ WaveSpace) :
    (∑' i, ∫⁻ x, ‖kernelColumn K (e i) x‖ₑ ^ 2) = ∫⁻ z, ‖K z‖ₑ ^ 2 := by
  refine (lintegral_tsum (fun i => (kernelColumn_meas hm (e i)).eNorm.pow_const (2 : ℕ))).symm.trans ?_
  refine Eq.trans ?_ (lintegral_prod _ (hm.aestronglyMeasurable.eNorm.pow_const (2 : ℕ))).symm
  apply lintegral_congr_ae
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  filter_upwards [hm.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with x hx hix
  exact slice_parseval e ((memLp_two_iff_integrable_sq_norm hx).mpr hix)

/-- The matrix coefficients of an L² kernel have the same squared mass as
the kernel, with the input basis indexed first. -/
theorem kernel_parseval (K : ℝ × ℝ → ℂ) (hm : MemLp K 2 volume)
    (e : HilbertBasis ℕ ℂ WaveSpace) :
    (∑' i : ℕ × ℕ, ‖kernelEntry K (e i.1) (e i.2)‖ₑ ^ 2) = ∫⁻ z : ℝ × ℝ, ‖K z‖ₑ ^ 2 := by
  rw [tsum_prod', ← kernelColumn_parseval hm e]
  refine tsum_congr fun i => ?_
  have hi : MemLp (kernelColumn K (e i)) 2 volume := by
    have hf : (∫⁻ z, ‖K z‖ₑ ^ 2) < ∞ := by
      simpa using (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
        (by norm_num) hm.aestronglyMeasurable).mp hm
    rw [← kernelColumn_parseval hm e] at hf
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      (by norm_num) (kernelColumn_meas hm (e i))]
    simpa using (le_tsum (fun j => ∫⁻ x, ‖kernelColumn K (e j) x‖ₑ ^ 2) i).trans_lt hf
  rw [← wave_mass hi, ← e.tsum_eNorm_inner_sq]
  refine tsum_congr fun j => ?_
  have he : kernelEntry K (e i) (e j) = inner ℂ (e j) (hi.toLp _) := by
    unfold kernelEntry
    refine (integral_prod _ (kernel_pair_integrable hm (e i) (e j))).trans ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, kernelColumn, ← integral_mul_const]
    simp only [mul_assoc]
  exact congrArg (fun a : ℂ => ‖a‖ₑ ^ 2) he

#print axioms kernel_parseval
end Wigner.Walk
