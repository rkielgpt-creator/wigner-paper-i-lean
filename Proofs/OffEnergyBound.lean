module
public import OffEnergyBands
public import OffEnergySchur

@[expose] public section

/-! Summation over all energy bands. The near-diagonal estimate only
requires a norm estimate on each input band. The far estimate only
requires matrix coefficients between the two specified bands. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Finset Filter
open scoped ComplexInnerProductSpace Topology

variable {d : ℕ} {F : PhysicalH d →L[ℂ] PhysicalH d} {B C c : ℝ}

structure BandSchurData (F : PhysicalH d →L[ℂ] PhysicalH d) (B C c : ℝ) : Prop where
  input_nonneg : 0 ≤ B
  off_nonneg : 0 ≤ C
  rate : 0 < c
  input : ∀ (i : ℕ) (u : PhysicalH d), Band ((2:ℝ)^i) u → ‖F u‖ ≤ B*‖u‖
  far : ∀ (i j : ℕ) (v u : PhysicalH d), Band ((2:ℝ)^i) v → Band ((2:ℝ)^j) u →
    8 * min ((2:ℝ)^i) ((2:ℝ)^j) ≤ max ((2:ℝ)^i) ((2:ℝ)^j) →
    ‖⟪v,F u⟫‖ ≤ C * Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j)) * (‖v‖*‖u‖)

theorem BandSchurData.coeff (h : BandSchurData F B C c) {v u : PhysicalH d} {i j : ℕ}
    (hv : Band ((2:ℝ)^i) v) (hu : Band ((2:ℝ)^j) u) :
    ‖⟪v,F u⟫‖ ≤ blockMajor B C c i j * (‖v‖*‖u‖) := by
  unfold blockMajor
  split
  · have hC := h.off_nonneg
    calc
      _ ≤ ‖v‖ * ‖F u‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left (h.input j u hu) (norm_nonneg _)
      _ = B * (‖v‖*‖u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rename_i hf
    rw [zero_add]
    exact h.far i j v u hv hu (separated_band hf)

theorem BandSchurData.partial (h : BandSchurData F B C c) (hd : 0 < d)
    (v u : PhysicalH d) (s : Finset (Fin d → ℕ)) :
    ‖⟪∑ k ∈ s, mode v k,F (∑ k ∈ s, mode u k)⟫‖ ≤
      blockCost B C c * (‖∑ k ∈ s, mode v k‖^2 + ‖∑ k ∈ s, mode u k‖^2)/2 := by
  rw [← partialBand_sum,← partialBand_sum,
    band_sum_square _ (partialBand_mem hd v s),band_sum_square _ (partialBand_mem hd u s),
    map_sum,sum_inner]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (blockMajor_sum h.input_nonneg h.off_nonneg h.rate _ _
    (fun i => ‖partialBand v s i‖) (fun j => ‖partialBand u s j‖))
  intro i _
  rw [inner_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    h.coeff (partialBand_mem hd v s i) (partialBand_mem hd u s j))

theorem BandSchurData.pair (h : BandSchurData F B C c) (hd : 0 < d)
    (v u : PhysicalH d) :
    ‖⟪v,F u⟫‖ ≤ blockCost B C c * (‖v‖^2 + ‖u‖^2)/2 := by
  have hv : Tendsto (fun s : Finset (Fin d → ℕ) => ∑ k ∈ s, mode v k) atTop (𝓝 v) :=
    mode_sum v
  have hu : Tendsto (fun s : Finset (Fin d → ℕ) => ∑ k ∈ s, mode u k) atTop (𝓝 u) :=
    mode_sum u
  exact le_of_tendsto_of_tendsto
    (hv.inner (F.continuous.continuousAt.tendsto.comp hu)).norm
    ((tendsto_const_nhds.mul ((hv.norm.pow 2).add (hu.norm.pow 2))).div_const 2)
    (Eventually.of_forall (h.partial hd v u))

theorem BandSchurData.norm_bound (h : BandSchurData F B C c) (hd : 0 < d) :
    ‖F‖ ≤ blockCost B C c := by
  have h₀ : 0 ≤ blockCost B C c := by
    have hb := h.input_nonneg
    have hc := h.off_nonneg
    have h' : 0 < 1-Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.rate))
    unfold blockCost
    positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h₀
  intro u hu
  by_cases hz : F u = 0
  · simpa [hz] using h₀
  have hn := (norm_pos_iff.mpr hz).ne'
  let v : PhysicalH d := ((‖F u‖:ℂ)⁻¹) • F u
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ hn]
  have hp := h.pair hd v u
  rw [hv,hu] at hp
  have he : ‖⟪v,F u⟫‖ = ‖F u‖ := by
    unfold v
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_conj,norm_inv,
      norm_pow,Complex.norm_real,norm_norm,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq,inv_mul_cancel_left₀ hn]
  rw [he] at hp
  linarith

#print axioms BandSchurData.partial
#print axioms BandSchurData.pair
#print axioms BandSchurData.norm_bound
end Flandrin.Graph
