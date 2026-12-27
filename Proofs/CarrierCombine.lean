module
public import CarrierSmoothing
public import CarrierModPacket

@[expose] public section

/-! The coefficient bound for the moving basis gives an L¹ bound on
its densities independent of the Gaussian width. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped SchwartzMap

theorem combine_packet_mixtures {n : ℕ} (a C : ℝ) (hC : 0 ≤ C)
    (d : Fin n → ℝ → ℂ) (hd : ∀ i, Continuous (d i)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (s : Fin n → 𝓢(ℝ, ℂ)) (φ : ℝ → WaveSpace) (ρ : ℂ),
    Continuous φ → (∀ j, (s j).toLp 2 (volume : Measure ℝ) =
      ρ • ∫ y in Icc (-a) a, d j y • φ y) →
    ∀ b : Fin n → ℂ, (∀ j, ‖b j‖ ≤ C) →
    ∃ w : ℝ → ℂ, Continuous w ∧ (∫ y in Icc (-a) a, ‖w y‖) ≤ W ∧
      (∑ j, b j • s j).toLp 2 (volume : Measure ℝ) =
        ρ • ∫ y in Icc (-a) a, w y • φ y := by
  let D (y : ℝ) := ∑ j, C * ‖d j y‖
  have hD : Continuous D := continuous_finsetSum _ fun j _ => (hd j).norm.const_mul C
  refine ⟨∫ y in Icc (-a) a, D y, integral_nonneg (fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg hC (norm_nonneg _)), ?_⟩
  intro s φ ρ hφ hs b hb
  let w (y : ℝ) := ∑ j, b j * d j y
  have hw : Continuous w := continuous_finsetSum _ fun j _ => (hd j).const_mul _
  refine ⟨w, hw, ?_, ?_⟩
  · refine integral_mono (hw.norm.integrableOn_Icc) (hD.integrableOn_Icc) fun y =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
  · change SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) _ = _
    rw [map_sum]
    simp_rw [map_smul, SchwartzMap.toLpCLM_apply, hs, w, Finset.sum_smul]
    rw [integral_finsetSum, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, ← integral_smul]
      simp_rw [mul_smul]
    · exact fun j _ => (((hd j).const_mul _).smul hφ).integrableOn_Icc

theorem carrier_width_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun M : ℝ => √(a/M)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [sqrt_zero,id_eq] using
      (tendsto_const_nhds (x:=a) |>.div_atTop (tendsto_id (α:=ℝ))).sqrt
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    exact Real.sqrt_pos_of_pos (div_pos ha hM)

#print axioms combine_packet_mixtures
#print axioms carrier_width_tendsto
end Wigner.NegativeCorrection
