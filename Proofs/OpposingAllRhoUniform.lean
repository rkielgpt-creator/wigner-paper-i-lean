module
public import OpposingAllRhoGain

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Comparable

variable {a b c d r K : ℝ}

/-- The full range of input radii. On the compact range ρ ≥ v the
change of W to ρ²W transfers the original kernel to the unit chart. -/
theorem radial_all (hp : Panel a b c d r) (e : ℝ) (hK : 0 ≤ K) :
    ∃ ε, 0 < ε ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      (∀ i, (f i).eta ≤ K*(f i).rho) →
      ∃ C, 0 ≤ C ∧ ∀ i (n : ℕ), 1 ≤ n →
        WholeBound (radialBand e j χ (H i) n (f i))
          (C*gain n (f i).kappa*min 1 (√((f i).M))) := by
  obtain ⟨w,u,hw,hu,hs⟩ := radial_uniform hp e hK
  let v := min u 1
  have hv : 0 < v := lt_min hu one_pos
  have ha := hp.margin.trans hp.left
  have hb : v^2*a ≤ b := (mul_le_of_le_one_left ha.le
    (pow_le_one₀ hv.le (min_le_right _ _))).trans hp.input
  obtain ⟨r',hp'⟩ := panel_exists (show 0 < v^2*a by positivity)
    (hp.margin.trans hp.right) hb hp.output
  obtain ⟨w',_,hw',_,ht⟩ := radial_uniform hp' e hK
  let ε := min 1 (min w w')
  refine ⟨ε,lt_min one_pos (lt_min hw hw'),?_⟩
  intro I f H j L χ hS hh hχ hk
  have he : ε ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have he' : ε ≤ w' := (min_le_right _ _).trans (min_le_right _ _)
  have hu' {J : Type} (P : J → I) : UniformChartMaskDot a b c d (fun i => H (P i)) := by
    obtain ⟨S,hc,hi,hz⟩ := hh.space
    exact ⟨fun i => hh.smooth (P i),⟨S,hc,hi,fun i => hz (P i)⟩,
      fun i => hh.band (P i),hh.control.pre P⟩
  let J := {i : I // (f i).rho ≤ v}
  let P := {i : I // v ≤ (f i).rho}
  obtain ⟨C,hC,h₁⟩ := hs J (fun i => f i) (fun i => H i) j L χ
    (fun i => (hS i).extend he) (hu' Subtype.val) hχ
    (Or.inl (fun i => ⟨i.property.trans (min_le_left _ _),hk i⟩))
  have hr (i : P) : (f i).rho ∈ Icc v 1 := ⟨i.property,(hS i).rho_le⟩
  have hH := rescale_mask (f:=fun i : P => f i) ha hv hr (hu' Subtype.val)
  obtain ⟨D,hD,h₂⟩ := ht P (fun i => unitParams (f i)) _ j L χ
    (fun i => unit_shell ((hS i).extend he')) hH hχ (Or.inr (fun _ => rfl))
  refine ⟨max C (D/v^2),le_max_of_le_left hC,?_⟩
  intro i n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg := gain_nonneg hn' (hS i).kappa_pos
  have hm := price_nonneg (f i)
  rcases le_total (f i).rho v with hi|hi
  · exact (h₁ ⟨i,hi⟩ n hn).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hg) hm)
  · have h := h₂ ⟨i,hi⟩ n hn
    rw [unit_band] at h
    exact h.mono ((unit_gain (hS i) (min_le_left _ _) hv hi hn' hD).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hg) hm))

#print axioms radial_all

end Comparable
end Flandrin.OpposingTemporal.Stationary.Low
