module
public import WeylPlancherel
public import WeylPairing
public import KernelParseval
public import WeylDensity

@[expose] public section

/-!
# The Weyl matrix on arbitrary square-integrable symbols
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
The kernel and its Fourier integral are first used on Schwartz symbols.
The bounded Hermite coefficient map then extends by density.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap ENNReal

open scoped NNReal
open Filter Topology

abbrev SymbolSpace := Lp ℂ 2 (volume : Measure ℂ)

variable {h : ℝ} (hh : 0 < h)

theorem weyl_entry (a : SymbolSpace) (i : ℕ × ℕ) :
    inner ℂ (star a) (matrixLp hh i) = ∫ z, a z * matrixWave hh i z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star a, (matrixWave_memLp hh i).coeFn_toLp] with z hz hw
  rw [matrixLp, hw, hz, RCLike.inner_apply]
  simp [mul_comm]

theorem weyl_kernel_entry (a : 𝓢(ℂ, ℂ)) (i : ℕ × ℕ) :
    inner ℂ (star (a.toLp 2 volume)) (matrixLp hh i) =
      kernelEntry (weylKernel h a) (hermiteBasis hh i.1) (hermiteBasis hh i.2) := by
  obtain ⟨f,hf⟩ := hermite_schwartz hh i.1
  obtain ⟨g,hg⟩ := hermite_schwartz hh i.2
  rw [weyl_entry, hermiteBasis_coe, ← hf, ← hg]
  refine Eq.trans ?_ ((weylKernel_pairing hh a f g (weylKernel_memLp hh a)).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [a.coeFn_toLp (p := 2) (by norm_num) volume] with z hz
    rw [hz, matrixWave, ← hf, ← hg, wignerLp_schwartz]
  · unfold kernelEntry
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (f.coeFn_toLp (p := 2) (by norm_num) volume), Measure.quasiMeasurePreserving_fst.ae
      (g.coeFn_toLp (p := 2) (by norm_num) volume)] with z h₁ h₂
    rw [h₁, h₂]

theorem sq_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
    (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem symbol_mass (a : 𝓢(ℂ, ℂ)) :
    ‖a.toLp 2 (volume : Measure ℂ)‖ ^ 2 = ∫ z, ‖a z‖ ^ 2 := by
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mp
  rw [sq_mass (a.memLp 2 (by norm_num) volume), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    a.toLp_of_ne_zero (by norm_num), Lp.eNorm_toLp]
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure ℂ))
    (p := (2 : ℝ≥0)) (by norm_num) a.continuous.aestronglyMeasurable

theorem symbolStar_norm (a : SymbolSpace) : ‖star a‖ = ‖a‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [Lp.coeFn_star a] with x hx
  rw [hx, Pi.star_apply, norm_star]

theorem matrix_parseval_schwartz (a : 𝓢(ℂ, ℂ)) :
    (∑' i, ‖inner ℂ (star (a.toLp 2 volume)) (matrixLp hh i)‖ ^ 2) =
      (2*π*h)⁻¹ * ‖star (a.toLp 2 (volume : Measure ℂ))‖ ^ 2 := by
  have hs := summable_of_sum_le (fun _ => sq_nonneg _)
    (scaled_bessel (c := (2*π*h)⁻¹) (by positivity) (matrixLp hh)
      (matrix_inner hh) (star (a.toLp 2 volume)))
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (by positivity)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs,
    symbolStar_norm, symbol_mass, ← weylKernel_norm_sq hh, sq_mass (weylKernel_memLp hh a)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, weyl_kernel_entry]
  exact kernel_parseval _ (weylKernel_memLp hh a) (hermiteBasis hh)

theorem matrix_parseval (a : SymbolSpace) :
    HasSum (fun i => ‖inner ℂ (star a) (matrixLp hh i)‖ ^ 2)
      ((2*π*h)⁻¹ * ‖a‖ ^ 2) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2)
    (μ := (volume : Measure ℂ)) (by norm_num)
  have hi : Isometry (star : SymbolSpace → SymbolSpace) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [Lp.coeFn_sub (star x) (star y), Lp.coeFn_sub x y,
      Lp.coeFn_star x, Lp.coeFn_star y] with z h₁ h₂ hx hy
    rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hx, hy, Pi.star_apply, Pi.star_apply,
      ← star_sub, norm_star]
  have hd' : DenseRange (fun a : 𝓢(ℂ, ℂ) => star (a.toLp 2 volume)) :=
    ((show Function.Involutive (star : SymbolSpace → SymbolSpace) from star_involutive).surjective.denseRange.comp hd hi.continuous)
  simpa only [symbolStar_norm] using dense_parseval (c := (2*π*h)⁻¹) (by positivity)
    _ (matrix_inner hh) _ hd' (matrix_parseval_schwartz hh) (star a)

#print axioms weyl_kernel_entry
#print axioms matrix_parseval
end Wigner.Walk
