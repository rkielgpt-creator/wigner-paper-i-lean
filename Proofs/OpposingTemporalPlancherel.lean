module
public import OpposingTemporalError
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Identify the pointwise Fourier integral
of an L¹ ∩ L² function with its Hilbert-space transform whenever the
integral is square integrable. This suffices for the temporal estimate.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real FourierTransform Set
open Flandrin.OpposingCutoff
open scoped SchwartzMap InnerProductSpace ComplexConjugate

variable {f : ℝ → ℂ}

theorem fourier_pair (hf : Integrable f) (g : 𝓢(ℝ,ℂ)) :
    (∫ w, conj (𝓕 f w) * g w) = ∫ x, conj (f x) * 𝓕⁻ g x := by
  let F (w x : ℝ) := (conj (f x) * g w) * wave (2*π*(w*x))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Integrable (fun x => conj (f x)) := Complex.conjCLE.integrable_comp_iff.mpr hf
    have hw : Continuous (fun p : ℝ × ℝ => wave (2*π*(p.1*p.2))) :=
      wave_continuous.comp (by fun_prop)
    exact (hc.mul_prod g.integrable).swap.mul_bdd hw.aestronglyMeasurable
      (ae_of_all _ fun p => (norm_wave _).le)
  calc
    _ = ∫ w, ∫ x, F w x := by
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change conj (𝓕 f w) * g w = ∫ x, F w x
      rw [Real.fourier_eq',← integral_conj,← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [F,wave,Real.inner_apply,smul_eq_mul,map_mul,← Complex.exp_conj,
        Complex.conj_ofReal,Complex.conj_I]
      rw [show (↑(-2*π*(x*w)):ℂ) * -Complex.I = ↑(2*π*(w*x)) * Complex.I by
        rw [show (-2*π*(x*w)) = -(2*π*(w*x)) by ring,Complex.ofReal_neg,neg_mul_neg] ]
      ring
    _ = ∫ x, ∫ w, F w x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ w, F w x) = conj (f x) * 𝓕⁻ g x
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      simp only [F,wave,Real.inner_apply,smul_eq_mul]
      ring

theorem ltwo_fourier (h₁ : Integrable f) (h₂ : MemLp f 2) (hg : MemLp (𝓕 f) 2) :
    ltwo (𝓕 f) = ltwo f := by
  have hp : hg.toLp (𝓕 f) = 𝓕 (h₂.toLp f) := by
    apply ext_inner_right ℂ
    intro v
    apply DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E:=ℝ) (F:=ℂ) (p:=2) (μ:=volume) ENNReal.ofNat_ne_top)
      (p := fun v => ⟪hg.toLp (𝓕 f),v⟫_ℂ = ⟪𝓕 (h₂.toLp f),v⟫_ℂ) v
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    intro g
    rw [SchwartzMap.toLpCLM_apply]
    have he := Lp.inner_fourier_eq (h₂.toLp f) ((𝓕⁻ g).toLp 2)
    rw [SchwartzMap.toLp_fourier_eq,fourier_fourierInv_eq] at he
    rw [he,L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((fourier_pair h₁ g).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp,g.coeFn_toLp two_ne_zero] with w hx hy
      rw [RCLike.inner_apply', hx, hy]
    · apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp,(𝓕⁻ g).coeFn_toLp two_ne_zero] with x hx hy
      rw [RCLike.inner_apply', hx, hy]
  rw [ltwo_toLp hg,ltwo_toLp h₂,hp,Lp.norm_fourier_eq]

#print axioms fourier_pair
#print axioms ltwo_fourier
end Flandrin.OpposingTemporal
