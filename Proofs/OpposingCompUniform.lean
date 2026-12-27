module
public import OpposingCompFamily

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace


variable {a b c d e r K : ℝ}

/-- A summable substitute for the piecewise harmonic gain in §6.7.
The bound includes the actual complex angular coefficient, Gaussian,
time weights and the return to undilated energy coordinates. -/
theorem radial_uniform (hp : Panel a b c d r) (e : ℝ) (hK : 0 ≤ K) :
    ∃ ε u, 0 < ε ∧ 0 < u ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      TinyOrUnit K u f → ∃ C, 0 ≤ C ∧ ∀ i (n : ℕ), 1 ≤ n →
        WholeBound (radialBand e j χ (H i) n (f i)) (C*gain n (f i).kappa*min 1 (√((f i).M))) := by
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  obtain ⟨w,u,hw,hu,hh⟩ := harmonic_uniform hp e hK
  let ε := min w (min (δ/2) (1/(8*shearB e)))
  have hβ := shear_pos e
  have he : 0 < ε := lt_min hw (lt_min (half_pos hb.radius) (by positivity))
  have hd : 2*ε ≤ δ := by
    have : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε : ε ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,u,he,hu,?_⟩
  intro ι f H j L χ hs hH hχ ht
  have hJ (k : Bool) := changed_masks hp hb hd hε k hs hH
  have h₁ (i) : Shell w L (f i) := (hs i).extend (min_le_left _ _)
  obtain ⟨C,hC,hF⟩ := hh ι f H j L χ h₁ hH hχ ht
  obtain ⟨D,hD,hA⟩ := hh ι f _ j L χ h₁ (hJ true) hχ ht
  obtain ⟨E,hE,hB⟩ := hh ι f _ j L χ h₁ (hJ false) hχ ht

  let M := C+D+E
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨‖sphericalConstant‖ * (60*M),by positivity,?_⟩
  intro i n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hg := gain_nonneg (zero_lt_one.trans_le hn') (hs i).kappa_pos
  have hm := price_nonneg (f i)
  have hj (G : VAmplitude) (hc : ChartMask a b c d G) :=
    nonres_harmonic_joint_dot hp hb hd hε (hs i) j n hχ hc
  have hH' := hH.chartMask i
  have hJ' (k) := (hJ k).chartMask i
  have hf := angular_bound (hj _ hH') (hj _ (hJ' true)) (hj _ (hJ' false))
    (harmonic_mode hp hb hd hε (hs i) hH' hJ' j n hχ)
    (hH'.zero_family e j n χ (f i)) hn' (hs i).kappa_pos (mul_nonneg hM hm)
    (fun θ => (hF i n θ).mono (mul_le_mul_of_nonneg_right (by unfold M; linarith) hm))
    (fun θ => (hA i n θ).mono (mul_le_mul_of_nonneg_right (by unfold M; linarith) hm))
    (fun θ => (hB i n θ).mono (mul_le_mul_of_nonneg_right (by unfold M; linarith) hm))
  refine (radial_lift_low hp hb hd hε j n hχ hH' (hs i) (by positivity) hf).mono ?_
  exact le_of_eq (by unfold price; ring)

#print axioms radial_uniform

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

