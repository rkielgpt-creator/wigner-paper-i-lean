module
public import WalkTransport
public import OvalWaveDilation
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-!
# The physical Fourier quarter-turn
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 at 32b38a93.

At unit Planck scale, dilating the output of the Plancherel transform
replaces its phase -2πixy by -ixy. We conjugate displaced parity first on
Schwartz functions and then on the full wave space by density.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real MeasureTheory Filter FourierTransform
open scoped ComplexConjugate SchwartzMap

/-- The unitary Fourier transform in the phase convention of the walk. -/
def quarterFourier : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans (waveDilation (show 0 < (2 * π)⁻¹ by positivity))

/-- On a Schwartz input, the kernel is exp(-ixy) / √(2π). -/
theorem quarterFourier_ae (g : 𝓢(ℝ, ℂ)) :
    ⇑(quarterFourier (g.toLp 2 volume)) =ᵐ[volume] fun y : ℝ =>
      (√((2 * π)⁻¹) : ℂ) * ∫ x, Fock.oscillation 1 y x * g x := by
  have hR : 0 < (2 * π)⁻¹ := by positivity
  change ⇑(waveDilation hR (𝓕 (g.toLp 2 volume))) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  have hs : ∀ᵐ y : ℝ, (𝓕 g).toLp 2 volume ((2 * π)⁻¹ * y) = 𝓕 g ((2 * π)⁻¹ * y) :=
    (Measure.quasiMeasurePreserving_smul volume hR.ne').ae_eq_comp
      ((𝓕 g).coeFn_toLp (p := 2) (by norm_num) volume)
  filter_upwards [waveDilation_ae hR ((𝓕 g).toLp 2 volume), hs] with y hy he
  rw [hy, he, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun z : ℂ => (√((2 * π)⁻¹) : ℂ) * z) ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, Fock.oscillation, div_one,
    show -2 * π * x * ((2 * π)⁻¹ * y) = -(y * x) by field_simp,
    Complex.ofReal_neg]

private theorem parity_on_representative (q p : ℝ) {g : WaveSpace} {f : ℝ → ℂ}
    (he : ⇑g =ᵐ[volume] f) :
    ⇑(parityIsometry 1 q p g) =ᵐ[volume] parityWave 1 q p f := by
  have hr : ∀ᵐ x, g (2*q-x) = f (2*q-x) :=
    (Measure.measurePreserving_sub_left volume (2*q)).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [parity_ae 1 q p g, hr] with x hx hx'
  rw [hx, parityWave, parityWave, hx']

private theorem parity_schwartz (q p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ∃ ψ : 𝓢(ℝ, ℂ), ⇑ψ = parityWave 1 q p g := by
  let r := fun x : ℝ => 2*q-x
  have hr : Isometry r := by
    intro x y
    simp only [r, edist_dist, Real.dist_eq]
    rw [show 2*q-x-(2*q-y) = y-x by ring, abs_sub_comm]
  let a := fun x : ℝ => p*(2*(x-q))
  let m := fun x : ℝ => Complex.exp (↑(a x) * Complex.I)
  have hm : Function.HasTemperateGrowth m :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (f := a) (by unfold a; fun_prop)
  let u := SchwartzMap.compCLMOfAntilipschitz ℂ (g := r) (by unfold r; fun_prop)
    hr.antilipschitzWith g
  refine ⟨SchwartzMap.smulLeftCLM ℂ m u, ?_⟩
  funext x
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, parityWave]
  change m x * g (2*q-x) = _
  simp [m, a, Fock.oscillation, ← Complex.exp_conj, map_ofNat]

private theorem integral_parity (q p y : ℝ) (g : ℝ → ℂ) :
    (∫ x, Fock.oscillation 1 y x * parityWave 1 q p g x) =
      conj (Fock.oscillation 1 (-q) (2*(y-p))) * ∫ x, Fock.oscillation 1 (2*p-y) x * g x := by
  rw [← integral_sub_left_eq_self _ volume (2*q), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [parityWave, sub_sub_cancel, ← mul_assoc, ← mul_assoc]
  refine congrArg (fun z : ℂ => z * g x) ?_
  simp only [Fock.oscillation, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, div_one]
  push_cast
  apply congrArg Complex.exp
  ring

private theorem quarterFourier_parity_schwartz (q p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    parityIsometry 1 p (-q) (quarterFourier (g.toLp 2 volume)) =
      quarterFourier (parityIsometry 1 q p (g.toLp 2 volume)) := by
  obtain ⟨ψ, hψ⟩ := parity_schwartz q p g
  have he : parityIsometry 1 q p (g.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    refine (parity_on_representative q p (g := g.toLp 2 volume) (f := g)
      (g.coeFn_toLp (p := 2) (by norm_num) volume)).trans ?_
    rw [← hψ]
    exact (ψ.coeFn_toLp (p := 2) (by norm_num) volume).symm
  rw [he]
  apply Lp.ext
  filter_upwards [parity_on_representative p (-q) (g := quarterFourier (g.toLp 2 volume))
    (quarterFourier_ae g), quarterFourier_ae ψ] with y hy hψy
  rw [hy, hψy, parityWave, hψ, integral_parity, mul_left_comm]

/-- Fourier conjugation sends displaced parity at (q,p) to displaced parity at (p,-q). -/
theorem quarterFourier_parity (q p : ℝ) (g : WaveSpace) :
    parityIsometry 1 p (-q) (quarterFourier g) =
      quarterFourier (parityIsometry 1 q p g) := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ)) (by norm_num)
  refine hd.induction_on (p := fun f => parityIsometry 1 p (-q) (quarterFourier f) =
    quarterFourier (parityIsometry 1 q p f)) g ?_ ?_
  · exact isClosed_eq ((parityIsometry 1 p (-q)).continuous.comp quarterFourier.continuous)
      (quarterFourier.continuous.comp (parityIsometry 1 q p).continuous)
  exact quarterFourier_parity_schwartz q p

theorem implements_quarter : Implements phaseQuarter := by
  refine ⟨quarterFourier, fun f g z => ?_⟩
  rw [wignerLp_inner, wignerLp_inner, phaseQuarter, quarterFourier_parity,
    LinearIsometryEquiv.inner_map_map]

#print axioms quarterFourier_ae
#print axioms quarterFourier_parity
#print axioms implements_quarter
end Wigner.Walk
