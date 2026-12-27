module
public import FixedCountKernel
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! # Fourier transform of translation in vector-valued L²

Extend the Schwartz identity by continuity before applying Plancherel.
-/
noncomputable section
namespace Flandrin.FixedCount.Transfer
open MeasureTheory Filter Topology SchwartzMap FourierTransform
open scoped SchwartzMap ComplexInnerProductSpace

variable {E H : Type*}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Wave (E H : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup H] :=
  Lp H 2 (volume : Measure E)

def right (s : E) : Wave E H →ₗᵢ[ℂ] Wave E H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume s)

theorem right_ae (s : E) (f : Wave E H) :
    ∀ᵐ x, right s f x = f (x+s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume _)

theorem continuous_right (f : Wave E H) : Continuous (fun s => right s f) := by
  let T : C(E × E, E) := ⟨fun y => y.2 + y.1, continuous_snd.add continuous_fst⟩
  have hm (s : E) : MeasurePreserving (T.curry s) volume volume :=
    measurePreserving_add_right volume s
  exact (continuous_const (y := f)).compMeasurePreservingLp T.curry.continuous hm (by norm_num)

theorem right_zero (f : Wave E H) : right (0:E) f = f := by
  apply Lp.ext
  filter_upwards [right_ae (0:E) f] with x hx
  rw [hx, add_zero]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
def char (s x : E) : ℂ := Complex.exp (↑(2 * Real.pi * inner ℝ s x) * Complex.I)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_char (s x : E) : ‖char s x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem modulate_mem (s : E) (f : Wave E H) :
    MemLp (fun x => char s x • f x) 2 volume := by
  have hc : Continuous (char s) := by unfold char; fun_prop
  exact (Lp.memLp f).of_le (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun _ => by simp [norm_smul,norm_char])

def modulate (s : E) (f : Wave E H) : Wave E H := (modulate_mem s f).toLp _

theorem modulate_ae (s : E) (f : Wave E H) :
    ∀ᵐ x, modulate s f x = char s x • f x := (modulate_mem s f).coeFn_toLp

theorem continuous_modulate (s : E) : Continuous (modulate s : Wave E H → Wave E H) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (modulate s f) (modulate s g), Lp.coeFn_sub f g,
    modulate_ae s f, modulate_ae s g] with x h h₀ h₁ h₂
  rw [h,h₀,Pi.sub_apply,Pi.sub_apply,h₁,h₂,← smul_sub,norm_smul,norm_char,one_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
def schwartzRight (s : E) (f : 𝓢(E,H)) : 𝓢(E,H) :=
  compCLMOfAntilipschitz ℂ
    (Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const s))
    (isometry_add_right s).antilipschitzWith f

theorem right_schwartz (s : E) (f : 𝓢(E,H)) :
    right s (f.toLp 2) = (schwartzRight s f).toLp 2 := by
  have hm := (measurePreserving_add_right volume s).quasiMeasurePreserving
  have h₀ : ∀ᵐ x, (f.toLp 2) x = f x := f.coeFn_toLp (p := 2) (by norm_num) (volume : Measure E)
  apply Lp.ext
  filter_upwards [right_ae s (f.toLp 2),hm.ae h₀,
    (schwartzRight s f).coeFn_toLp (p := 2) (by norm_num) (volume : Measure E)] with x h h₁ h₂
  rw [h,h₁,h₂]
  rfl


theorem fourier_schwartzRight (s : E) (f : 𝓢(E,H)) (x : E) :
    𝓕 (schwartzRight s f) x = char s x • 𝓕 f x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) f s) x
  rw [Circle.smul_def,Real.fourierChar_apply] at h
  exact h

variable [CompleteSpace H]

theorem fourier_right (s : E) (f : Wave E H) : 𝓕 (right s f) = modulate s (𝓕 f) := by
  refine DenseRange.induction_on (p := fun g => 𝓕 (right s g) = modulate s (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq (continuous_fourier.comp (right s).continuous)
      ((continuous_modulate s).comp continuous_fourier)
  intro g
  rw [SchwartzMap.toLpCLM_apply, right_schwartz, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (schwartzRight s g)).coeFn_toLp (p := 2) (by norm_num) (volume : Measure E),
    modulate_ae s ((𝓕 g).toLp 2), (𝓕 g).coeFn_toLp (p := 2) (by norm_num) (volume : Measure E)] with x h h₁ h₂
  rw [h,h₁,h₂,fourier_schwartzRight]

theorem inner_right (s : E) (g f : Wave E H) :
    ⟪g,right s f⟫ = ∫ y, char s y * ⟪(𝓕 g) y, (𝓕 f) y⟫ := by
  rw [← Lp.inner_fourier_eq, fourier_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modulate_ae s (𝓕 f)] with y hy
  rw [hy,inner_smul_right]

#print axioms inner_right
end Flandrin.FixedCount.Transfer
