module
public import OpposingLowTinyEndpoint
public import OpposingRetainedBox

@[expose] public section

/-! The common time and energy density for the actual low window
and its signed detuning and input-energy bands. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data)
open Flandrin.OpposingCutoff.Small (LowMask maskMeasure lowWeight lowWeight_bound diskMask
  diskMask_zero annularMask)
open scoped Real ComplexConjugate
variable {M q T e d : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

def lowDensity (e M : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (p : ℝ × ℝ) (U V : ℝ) : ℂ :=
  lowWeight e M j χ m p * ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency (1/M) p.1)^2)⁻¹ *
    retainedRadialGaussian (shearB e) (1/M) p.1 p.2 1 U V ℓ

def lowEnergyMask (M q s T : ℝ) :=
  retainedEnergyMask (annularMask s T) (diskMask T) (√M) (q*√M)

def lowJoint (e M q s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (v f : Data ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  lowDensity e M j χ m ℓ x.1 x.2.1 x.2.2 *
    (lowEnergyMask M q s T x.2 * (conj (v x.2.1)*f x.2.2))

theorem lowWeight_measurable (he : 0 < e) (hM : 0 < M) (j : ℕ) (hχ : Continuous χ)
    (hm : Measurable m) : Measurable (lowWeight e M j χ m) :=
  (hm.mul (Complex.continuous_ofReal.comp (hχ.comp (tubeCoordinate_continuous e))).measurable).mul
    (globalTubeWeight_continuous he (one_div_pos.mpr hM) M j).measurable

theorem lowJoint_measurable (he : 0 < e) (hM : 0 < M) (j : ℕ) (hχ : Continuous χ)
    (hm : Measurable m) (q s T : ℝ) (ℓ : ℕ) (v f : Data ℝ) :
    Measurable (lowJoint e M q s T j χ m ℓ v f) := by
  have hw := lowWeight_measurable he hM j hχ hm
  have hr : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      retainedRadialGaussian (shearB e) (1/M) x.1.1 x.1.2 1 x.2.1 x.2.2 ℓ) := by
    have hg := (retained_eigenvalue_continuous ℓ).measurable
    unfold retainedRadialGaussian coeffA coeffB coeffC frequency uMinus uPlus
    fun_prop
  have hE : Measurable (lowEnergyMask M q s T) := retainedEnergyMask_measurable _ _ _ _
  have hv := (Lp.stronglyMeasurable v).measurable
  have hf := (Lp.stronglyMeasurable f).measurable
  unfold lowJoint lowDensity
  exact (((hw.comp measurable_fst).mul (by unfold frequency;fun_prop)).mul hr).mul
    ((hE.comp measurable_snd).mul (by fun_prop))

theorem lowEnergyMask_inside (hM : 0 < M) (hq : 0 < q) (hT : 0 < T)
    {s U V : ℝ} (h : lowEnergyMask M q s T (U,V) ≠ 0) :
    U ≤ (2*T)^2*M ∧ V ≤ (2*T)^2*(q*√M)^2 := by
  refine ⟨le_of_not_gt (fun hx => h (tinyMask_outer hM hT q s hx)),?_⟩
  by_contra! hx
  have hv : 0 ≤ V := (by positivity : 0 ≤ (2*T)^2*(q*√M)^2).trans hx.le
  have hsq : 2*T ≤ (q*√M)⁻¹ * √V := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (Real.le_sqrt (by positivity) hv).mpr (by rw [mul_pow]; exact hx.le)
  have hz := diskMask_zero hT hsq
  rw [mul_pow,Real.sq_sqrt hv] at hz
  apply h
  rw [lowEnergyMask,retainedEnergyMask,hz,Complex.ofReal_zero,mul_zero]

end Wigner.Opposing.Tube
