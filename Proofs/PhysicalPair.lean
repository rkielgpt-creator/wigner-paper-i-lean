module
public import SeriesLaw
public import PhaseCont
public import ComplexClock

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Complex Set Filter Finset
open scoped ComplexConjugate Topology BigOperators
noncomputable section
theorem packetCut_majorant {d:ℕ} (rates:Fin d→ℝ) (z w:Fin d→ℂ) :
    ∃B:ℝ, ∀R,‖packetCut rates z w R‖≤B := by
  let f (i:Fin d) := phasePlane (z i) (w i)
  have hi : Integrable (fun x:Fin d→ℝ×ℝ=>∏ i,f i (x i)) (phaseVolume d) :=
    Integrable.fintype_prod (fun i=>phasePlane_L1 (z i) (w i))
  use ∫ x:Fin d→ℝ×ℝ, ‖∏ i,f i (x i)‖ ∂phaseVolume d
  intro R; unfold packetCut; simp_rw [wignerN_product]
  change ‖∫ x in {x|quadraticWindow rates x≤R}, (∏ i,f i (x i)) ∂phaseVolume d‖ ≤ _
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm (Eventually.of_forall (fun _=>norm_nonneg _)))
set_option maxHeartbeats 1300000 in
/-- Genuine pointwise coherent-packet spectral expansion from the full
physical Wigner integral, with no assumed angular spectral identification. -/
theorem physical_packet_series {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (z w:Fin (d+1)→ℂ)
    (R:ℝ) (hR:0<R) :
    packetCut (fun i=>(a i)⁻¹) z w R =
      (Real.sqrt Real.pi:ℂ)^(d+1)*superMode a (fun i=>2*z i*conj (w i)) R := by
  let rates (i:Fin (d+1)) := (a i)⁻¹
  let Z (i:Fin (d+1)) := 2*z i*conj (w i)
  let C : ℂ := (Real.sqrt Real.pi:ℂ)^(d+1)
  obtain ⟨B,hB⟩ := packetCut_majorant rates z w
  have hC : Continuous (fun R=>C*superMode a Z R) := continuous_const.mul (super_cont _ ha _)
  apply complex_clock_injective _ _ (packetCut_cont rates (inv_ne_zero (ha 0).ne') z w) hC B
    (‖C‖*∑' k,‖expCoeff Z k‖) hB (fun t=>by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (super_bounded a ha Z t) (norm_nonneg _)) _ R hR
  intro s hs
  rw [packetCut_transform rates (fun i=>(inv_pos.mpr (ha i)).le) z w s hs,integral_const_mul,super_transform a ha Z s hs]
  have h1 (i:Fin (d+1)) : 1/(1+s*rates i) = a i/(a i+s) := by
    dsimp [rates]; field_simp [(ha i).ne',(add_pos (ha i) hs).ne'] <;> ring
  have h2 (i:Fin (d+1)) : (1-s*rates i)/(1+s*rates i) = (a i-s)/(a i+s) := by
    dsimp [rates]; field_simp [(ha i).ne',(add_pos (ha i) hs).ne'] <;> ring
  have H (i:Fin (d+1)) : (Real.sqrt Real.pi:ℂ)/(1+↑(s*rates i)) *
     Complex.exp (2*z i*conj (w i)*((1-↑(s*rates i))/(1+↑(s*rates i)))) =
     ((Real.sqrt Real.pi:ℂ)*↑(a i/(a i+s))) * Complex.exp (Z i*↑((a i-s)/(a i+s))) := by
    have A := congrArg (fun x:ℝ=>(x:ℂ)) (h1 i)
    have D := congrArg (fun x:ℝ=>(x:ℂ)) (h2 i)
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_sub] at A D
    rw [D,show (Real.sqrt Real.pi:ℂ)/(1+↑(s*rates i))=(Real.sqrt Real.pi:ℂ)*(1/(1+↑(s*rates i))) by ring,A]
    simp only [Z,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub]
  simp_rw [H]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_fin]
  unfold C; ring
#print axioms physical_packet_series
end
end Flandrin
