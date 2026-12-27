module
public import OpposingTemporalInterchange
public import OpposingTemporalChart

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. The original temporal operator uses
variables z (time), t (output energy) and w (input energy). Show that
the transformed kernel used in the saddle and tail bounds is exactly
its angular Fourier transform in the output variable.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace

def original (z₀ z₁ L ρ : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ → ℂ) (t w : ℝ) : ℂ :=
  (↑(L*ρ):ℂ) * ∫ z in z₀..z₁, H z w t * wave (L * Θ z w t)

variable {a b c d z₀ z₁ L ρ : ℝ} {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem continuous_interval {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {F : X → ℝ → ℂ}
    (hF : Continuous (fun p : X × ℝ => F p.1 p.2)) (u v : ℝ) :
    Continuous (fun x => ∫ y in u..v, F x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF u v

theorem original_continuous (hΘ : Continuous (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2.1 p.2.2))
    (hH : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)) :
    Continuous (Function.uncurry (original z₀ z₁ L ρ Θ H)) := by
  let g (p : (ℝ × ℝ) × ℝ) := (p.2,p.1.2,p.1.1)
  have hg : Continuous g := by unfold g; fun_prop
  exact continuous_const.mul (continuous_interval
    (F:=fun p : ℝ × ℝ => fun z => H z p.2 p.1 * wave (L * Θ z p.2 p.1))
    ((hH.comp hg).mul (wave_continuous.comp (continuous_const.mul (hΘ.comp hg)))) z₀ z₁)

theorem transformed_continuous (hΘ : Continuous (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2.1 p.2.2))
    (hH : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2)) :
    Continuous (Function.uncurry (transformed c d z₀ z₁ L ρ Θ H)) := by
  let g (p : ((ℝ × ℝ) × ℝ) × ℝ) := (p.1.2,p.1.1.2,p.2)
  have hg : Continuous g := by unfold g; fun_prop
  let F (p : (ℝ × ℝ) × ℝ) (t : ℝ) := H p.2 p.1.2 t * wave (L * (Θ p.2 p.1.2 t - p.1.1*t))
  have hF : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => F p.1 p.2) :=
    (hH.comp hg).mul (wave_continuous.comp
      (continuous_const.mul ((hΘ.comp hg).sub (by fun_prop))))
  exact continuous_const.mul (continuous_interval
    (F:=fun p : ℝ × ℝ => fun z => ∫ t in c..d, F (p,z) t)
    (continuous_interval hF c d) z₀ z₁)

theorem original_support (hk : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], H z w t = 0)
    (t : ℝ) (ht : t ∉ Icc c d) (w : ℝ) (hw : w ∈ Icc a b) :
    original z₀ z₁ L ρ Θ H t w = 0 := by
  have he : EqOn (fun z => H z w t * wave (L * Θ z w t)) (fun _ => (0:ℂ)) [[z₀,z₁]] :=
    fun z hz => by simp only [hk t ht w hw z hz,zero_mul]
  rw [original,intervalIntegral.integral_congr he,intervalIntegral.integral_zero,mul_zero]

theorem swap_interval (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    {F : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry F)) :
    (∫ t in c..d, ∫ z in z₀..z₁, F t z) = (∫ z in z₀..z₁, ∫ t in c..d, F t z) := by
  simp only [intervalIntegral.integral_of_le hcd,intervalIntegral.integral_of_le hz]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem original_transform (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    (hΘ : Continuous (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2.1 p.2.2))
    (hH : Continuous (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    (hk : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], H z w t = 0)
    (x w : ℝ) (hw : w ∈ Icc a b) :
    angular L (fun t => original z₀ z₁ L ρ Θ H t w) x =
      transformed c d z₀ z₁ L ρ Θ H x w := by
  let F (t z : ℝ) := H z w t * wave (L * (Θ z w t - x*t))
  have hg : Continuous (fun p : ℝ × ℝ => (p.2,w,p.1)) := by fun_prop
  have hF : Continuous (Function.uncurry F) := (hH.comp hg).mul
    (wave_continuous.comp (continuous_const.mul ((hΘ.comp hg).sub (by fun_prop))))
  have h₀ (t : ℝ) (ht : t ∉ Icc c d) :
      wave (-L*x*t) * original z₀ z₁ L ρ Θ H t w = 0 := by
    rw [original_support hk t ht w hw,mul_zero]
  rw [angular_integral,← setIntegral_eq_integral_of_forall_compl_eq_zero h₀,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hcd]
  have he (t : ℝ) : wave (-L*x*t) * original z₀ z₁ L ρ Θ H t w =
      (↑(L*ρ):ℂ) * ∫ z in z₀..z₁, F t z := by
    rw [original,mul_left_comm,← intervalIntegral.integral_const_mul]
    apply congrArg
    apply intervalIntegral.integral_congr
    intro z _
    simp only [F,show L*(Θ z w t - x*t) = -L*x*t + L*Θ z w t by ring,wave_add]
    ring
  simp only [he,intervalIntegral.integral_const_mul]
  rw [swap_interval hcd hz hF,← mul_assoc,← Complex.ofReal_mul,← mul_assoc]
  rfl

#print axioms original_continuous
#print axioms transformed_continuous
#print axioms original_transform
end Flandrin.OpposingTemporal
