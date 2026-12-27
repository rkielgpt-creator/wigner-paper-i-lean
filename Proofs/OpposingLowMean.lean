module
public import OpposingLowCircle

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d C : ℝ} {F : ℝ → ℝ → ℝ → ℂ}
attribute [local instance] interval_volume

theorem jointly.apply (h : jointly F) (u : energy a b) :
    Continuous (fun p : ℝ × Circle => applyKernel (F p.2) u p.1) := by
  let k : C((ℝ × Circle) × Icc a b,ℂ) :=
    ⟨fun p => conj (F p.1.2 p.1.1 p.2), Complex.conjCLE.continuous.comp (h.comp
      (show Continuous (fun p : (ℝ × Circle) × Icc a b => ((p.1.2:ℝ),p.1.1,(p.2:ℝ))) by
        fun_prop))⟩
  let J := ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure (Icc a b)) ℂ
  let v (p : ℝ × Circle) := J (k.curry p)
  have hv : Continuous v := J.continuous.comp k.curry.continuous
  have he : (fun p : ℝ × Circle => applyKernel (F p.2) u p.1) = fun p => ⟪v p,u⟫_ℂ := by
    funext p
    rw [applyKernel,L2.inner_def]
    have hw : ∀ᵐ w : Icc a b, v p w = conj (F p.2 p.1 w) :=
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume (k.curry p)
    apply integral_congr_ae
    filter_upwards [hw] with w hw
    rw [RCLike.inner_apply',hw,starRingEnd_self_apply]
  rw [he]
  exact hv.inner continuous_const

theorem circle_mean {f : ℝ × Circle → ℂ} (hc : Continuous f)
    {S : Set ℝ} (hs : IsCompact S) (hz : ∀ U ∉ S, ∀ θ, f (U,θ) = 0)
    (hC : 0 ≤ C) (hb : ∀ θ : Circle, ltwo (fun U => f (U,θ)) ≤ C) :
    MemLp (fun U => ∫ θ : Circle, f (U,θ)) 2 ∧
      ltwo (fun U => ∫ θ : Circle, f (U,θ)) ≤ (2*Real.pi)*C := by
  let A (U : ℝ) := ∫ θ, f (U,θ)
  have ha : Continuous A := by
    have hi := continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun U θ => f (U,θ)) hc isCompact_univ
    simpa only [setIntegral_univ] using hi
  have hA : HasCompactSupport A := by
    apply HasCompactSupport.intro hs
    intro U hU
    simp only [A,hz U hU,integral_zero]
  have hm : MemLp A 2 := ha.memLp_of_hasCompactSupport hA
  refine ⟨hm,?_⟩
  let g (p : ℝ × Circle) := ‖f p‖^2
  have hg : HasCompactSupport g := by
    apply HasCompactSupport.intro (hs.prod isCompact_univ)
    intro p hp
    have hU : p.1 ∉ S := fun h => hp ⟨h,mem_univ _⟩
    change ‖f (p.1,p.2)‖^2 = 0
    simp [hz _ hU]
  have hi : Integrable g (volume.prod volume) :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport hg
  have h₂ : Integrable (fun U => ‖A U‖^2) := by
    exact (show MemLp A (↑(2:ℕ)) by norm_num; exact hm).integrable_norm_pow (by norm_num)
  have h₃ : (ltwo A)^2 ≤ ((2*Real.pi)*C)^2 := by
    rw [ltwo_sq]
    calc
      _ ≤ ∫ U : ℝ, (2*Real.pi)*∫ θ : Circle, g (U,θ) :=
        integral_mono h₂ (hi.integral_prod_left.const_mul _) fun U =>
          circle_cs (hc.comp (continuous_const.prodMk continuous_id))
      _ = (2*Real.pi)*∫ θ : Circle, ∫ U : ℝ, g (U,θ) := by
        rw [integral_const_mul,integral_integral_swap (f:=fun U θ => g (U,θ)) hi]
      _ ≤ (2*Real.pi)*∫ _ : Circle, C^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply integral_mono hi.integral_prod_right (integrable_const _)
        intro θ
        simpa only [ltwo_sq] using pow_le_pow_left₀ (ltwo_nonneg _) (hb θ) 2
      _ = _ := by
        have he : ∫ _ : Circle, C^2 = (2*Real.pi)*C^2 := by
          rw [← circle_length,← integral_mul_const]
          simp only [one_mul]
        rw [he]
        ring
  exact le_of_sq_le_sq h₃ (by positivity)

end Flandrin.OpposingTemporal.Stationary.Low
