module
public import SupplementGraphStripPair

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set FixedCount InverseCutoff
open scoped Matrix Matrix.Norms.Operator
variable {ε : ℝ}

/-- Scalar one-parameter input on the two fixed Haar windows, for the
particular annular array with its character and smooth amplitude. -/
def ScalarOddLine (d : ℕ) (ε : ℝ) (flip : Bool) :=
  ∀ δ ρ : ℝ, 0 < δ → δ < ρ → ∃ w₀ : ℝ, 0 < w₀ ∧
    ∀ w : ℝ, 0 < w → w ≤ w₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ R : ℝ, 1 ≤ R → ∀ n j : ℕ,
      StripScalar (shearAxis d (signedShear flip ε)) (shearAxis d (-signedShear flip ε))
        u (oddLeg w R n j) δ ρ C

theorem strip_decay (d : ℕ) (x : ℝ) :
    1 / (1+|x|)^d ≤ (1+2*π)^d * decay d x := by
  rw [decay,←mul_pow,show 1/(1+|x|)^d = (1/(1+|x|))^d by simp]
  apply pow_le_pow_left₀ (by positivity)
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),abs_mul,
    abs_of_pos (by positivity : 0 < 2*π)]
  nlinarith [Real.pi_pos,abs_nonneg x,mul_nonneg Real.pi_pos.le (abs_nonneg x)]

theorem one_line (hd : 0 < d) {flip : Bool} (hs : ScalarOddLine d ε flip) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ X : Leg,
      LineEstimate d ε flip X (oddLeg w) := by
  let P := shearAxis d (signedShear flip ε)
  let Q := shearAxis d (-signedShear flip ε)
  have hp : P.PosDef := shearAxis_positive _ _
  have hq : Q.IsSymm := shearAxis_symmetric _ _
  obtain ⟨σ,ρ,hρ,h⟩ := strip_data hd hp hq
  obtain ⟨u,hu,hU,hm⟩ := spWindow_product d hρ
  let δ := u/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hdu : δ ≤ u := by unfold δ; linarith
  have hdr : δ < ρ := by unfold δ; linarith
  obtain ⟨r,hr,hh⟩ := h δ hδ hdr.le
  obtain ⟨B,hB,hf⟩ := factor_decay hp
  obtain ⟨w₀,hw₀,hb⟩ := hs δ ρ hδ hdr
  refine ⟨min w₀ (r*(2*π)),by positivity,?_⟩
  intro w hw hw' X
  obtain ⟨C,hC,hL⟩ := hb w hw (le_min_iff.mp hw').1
  have ht : 0 ≤ stripVolume d δ ρ := Real.sqrt_nonneg _
  refine ⟨B * (1+2*π)^d * C * stripVolume d δ ρ,by positivity,?_⟩
  intro R hR n j x _ F G hF hG
  have hk := oddLeg_regular hw R hR n j
  have hy : Function.support (oddLeg w R n j) ⊆ Icc (-r) r := by
    intro y hyy
    apply abs_le.mp
    apply (oddLeg_small hR hw n j hyy).trans
    have hz := (le_min_iff.mp hw').2
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hwindows : ∀ S ∈ spWindow d δ, ∀ T ∈ spWindow d δ, S*T ∈ spWindow d ρ :=
    fun S hS T hT => hm _ (spWindow_mono hdu hS) _ (spWindow_mono hdu hT)
  rw [strip_pair hh x hk hy hF hG]
  have hl := hh.weyl hp hq hδ hρ hwindows x hk hy hC (hL _ (axis_param x).1 R hR n j) F
  apply (norm_inner_le_norm _ _).trans
  have he : (factor (x • P))⁻¹ ≤ B * ((1+2*π)^d * decay d x) :=
    (hf x).2.trans (by simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (strip_decay d x) hB.le)
  exact (mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_right he (by positivity))) (norm_nonneg G)).trans_eq (by ring)

#print axioms one_line
end Flandrin.Graph

