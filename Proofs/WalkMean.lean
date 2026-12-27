module
public import WalkProduct
public import WalkStrong
public import WeakAssembly
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Averaging ordered products over independent samples
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 52-73 at cb87dfbe, using Account 5's WeakAssembly operator.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior MeasureTheory Real

def uniformPoint (K : Set ℂ) : Measure ℂ :=
  ENNReal.ofReal π⁻¹ • volume.restrict K

theorem uniformPoint_prob {K : Set ℂ} (hK : volume K = ENNReal.ofReal π) :
    IsProbabilityMeasure (uniformPoint K) := by
  constructor
  rw [uniformPoint, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hK,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

lemma parity_flip (h : ℝ) (z : ℂ) (f g : WaveSpace) :
    inner ℂ g (parity h z f) = inner ℂ (parity h z g) f := by
  rw [← (parity h z).inner_map_map g (parity h z f),
    show parity h z (parity h z f) = f from parity_involutive h _ _ f]

theorem mean_parity {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K) (f g : WaveSpace) :
    inner ℂ g (localization hh hk f) =
    (h : ℂ)⁻¹ * ∫ z, inner ℂ g (parity h z f) ∂uniformPoint K := by
  rw [localization_inner, uniformPoint, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [wignerLp_inner, parity_flip]
  rw [integral_const_mul, Complex.real_smul, Complex.ofReal_inv]
  unfold parity
  ring

abbrev samples (μ : Measure ℂ) (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun _ => μ

set_option maxHeartbeats 800000 in
lemma continuous_ordered {h : ℝ} (hh : 0 < h) (k : ℕ) (f : WaveSpace) :
    Continuous (fun zs : Fin k → ℂ => ordered h (List.ofFn zs) f) := by
  induction k with
  | zero => simp [ordered, continuous_const]
  | succ k ih =>
    simp_rw [List.ofFn_succ, ordered_cons]
    have ht : Continuous (fun zs : Fin (k+1) → ℂ => fun i : Fin k => zs i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    have hz : Continuous (fun zs : Fin (k+1) → ℂ => zs 0) := continuous_apply 0
    have H := (continuous_parity hh).comp (hz.prodMk (ih.comp ht))
    simpa only [Function.comp_def] using H

lemma ordered_norm (h : ℝ) (zs : List ℂ) (f : WaveSpace) :
    ‖ordered h zs f‖ = ‖f‖ := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [ordered_cons, LinearIsometry.norm_map, ih]

set_option maxHeartbeats 800000 in
theorem samples_succ {h : ℝ} (hh : 0 < h) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (k : ℕ) (f g : WaveSpace) :
    (∫ zs, inner ℂ g (ordered h (List.ofFn zs) f) ∂samples μ (k+1)) =
      ∫ z, ∫ zs, inner ℂ (parity h z g) (ordered h (List.ofFn zs) f) ∂samples μ k ∂μ := by
  let F := fun p : ℂ × (Fin k → ℂ) =>
    inner ℂ (parity h p.1 g) (ordered h (List.ofFn p.2) f)
  have hc : Continuous F :=
    ((continuous_parity hh).comp (continuous_fst.prodMk continuous_const)).inner
      ((continuous_ordered hh k f).comp continuous_snd)
  have hi : Integrable F (μ.prod (samples μ k)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (‖g‖ * ‖f‖)
    exact Filter.Eventually.of_forall fun p => by
      unfold F
      exact (norm_inner_le_norm _ _).trans (by rw [LinearIsometry.norm_map, ordered_norm])
  change _ = ∫ z, ∫ zs, F (z,zs) ∂samples μ k ∂μ
  rw [← integral_prod F hi]
  let m := fun _ : Fin (k+1) => μ
  rw [← ((measurePreserving_piFinSuccAbove m 0).symm).integral_comp']
  apply integral_congr_ae
  filter_upwards with p
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    List.ofFn_succ, ordered_cons, parity_flip, F]

theorem localization_power {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) (k : ℕ) (f g : WaveSpace) :
    inner ℂ g ((localization hh hk ^ k) f) =
      ((h : ℂ)⁻¹)^k * ∫ zs, inner ℂ g (ordered h (List.ofFn zs) f) ∂samples (uniformPoint K) k := by
  let _ := uniformPoint_prob hK
  induction k generalizing g with
  | zero =>
    simp [ordered, integral_const]
  | succ k ih =>
    rw [pow_succ']
    change inner ℂ g (localization hh hk ((localization hh hk ^ k) f)) = _
    rw [mean_parity hh hk, samples_succ hh,
      pow_succ' (_ : ℂ)]
    simp_rw [parity_flip, ih]
    rw [integral_const_mul, mul_assoc]

#print axioms uniformPoint_prob
#print axioms mean_parity
#print axioms samples_succ
#print axioms localization_power
end Wigner.Walk
