module
public import PoissonRadon
public import ExteriorRamp

@[expose] public section

/-! The complementary filter strictly outside the actual projected mask. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology

def exteriorBeta (K : Set ℂ) (t x : ℝ) : ℝ :=
  1 + (2*π)⁻¹ * ∫ u : ℝ, volume.real {p | ray t u p ∈ K} / (x-u)^2

theorem exteriorBeta_ge_one (K : Set ℂ) (t x : ℝ) : 1 ≤ exteriorBeta K t x := by
  unfold exteriorBeta
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => div_nonneg
    measureReal_nonneg (sq_nonneg _))

theorem exterior_chord_integrable {K : Set ℂ} (hk : IsCompact K) {t x : ℝ}
    (hx : x ∉ lineProjection t '' K) :
    Integrable (fun u : ℝ => volume.real {p | ray t u p ∈ K} / (x-u)^2) := by
  have hc : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  obtain ⟨δ, hd, hball⟩ := Metric.mem_nhds_iff.mp
    ((hk.image hc).isClosed.isOpen_compl.mem_nhds hx)
  have hgap (u : ℝ) (hu : |x-u| < δ) : chordSlice K t u = 0 := by
    have ho : u ∉ lineProjection t '' K := hball (by
      rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact hu)
    have he : {p | ray t u p ∈ K} = ∅ := Set.eq_empty_of_forall_notMem
      (fun p hp => ho ⟨ray t u p, hp, lineProjection_ray t u p⟩)
    rw [chordSlice_eq_length hk.measurableSet, he]
    simp
  have hL : Integrable (chordSlice K t) :=
    radonSlice_integrable ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hk.measure_lt_top.ne)) t
  have hi := (exterior_ramp_integrable hL hd hgap).re.const_mul (-π)
  refine hi.congr (Eventually.of_forall fun u => ?_)
  change -π * (chordSlice K t u * (((-1)/(π*(x-u)^2):ℝ):ℂ)).re = _
  simp only [chordSlice_eq_length hk.measurableSet, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hp := Real.pi_pos.ne'
  by_cases hu : x - u = 0
  · simp [hu]
  field_simp


#print axioms exterior_chord_integrable

theorem exterior_chord {K : Set ℂ} (hk : IsCompact K) {t x : ℝ}
    (hx : x ∉ lineProjection t '' K) :
    Tendsto (fun s => 1 - (2:ℂ)⁻¹ * chordRamp s K t x) (𝓝[>] 0)
      (𝓝 (exteriorBeta K t x : ℂ)) := by
  have hc : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  obtain ⟨δ, hd, hball⟩ := Metric.mem_nhds_iff.mp
    ((hk.image hc).isClosed.isOpen_compl.mem_nhds hx)
  have hgap (u : ℝ) (hu : |x-u| < δ) : chordSlice K t u = 0 := by
    have ho : u ∉ lineProjection t '' K := hball (by
      rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact hu)
    have he : {p | ray t u p ∈ K} = ∅ := Set.eq_empty_of_forall_notMem
      (fun p hp => ho ⟨ray t u p, hp, lineProjection_ray t u p⟩)
    rw [chordSlice_eq_length hk.measurableSet, he]
    simp
  have hL : Integrable (chordSlice K t) :=
    radonSlice_integrable ((integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const hk.measure_lt_top.ne)) t
  have ht := exterior_ramp hL hd hgap
  have he : (∫ u : ℝ, chordSlice K t u * (((-1)/(π*(x-u)^2):ℝ):ℂ)) =
      ((-1/π : ℝ) : ℂ) * ↑(∫ u : ℝ, volume.real {p | ray t u p ∈ K} / (x-u)^2) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [chordSlice_eq_length hk.measurableSet, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at ht
  have hb := tendsto_const_nhds (x := (1:ℂ)) |>.sub (ht.const_mul ((2:ℂ)⁻¹))
  have hz : (exteriorBeta K t x : ℂ) = 1 - (2:ℂ)⁻¹ *
      (((-1/π : ℝ) : ℂ) * ↑(∫ u : ℝ, volume.real {p | ray t u p ∈ K} / (x-u)^2)) := by
    unfold exteriorBeta
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hz]
  exact hb

#print axioms exteriorBeta_ge_one
#print axioms exterior_chord
end Wigner.Fock
