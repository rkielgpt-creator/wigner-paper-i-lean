module
public import PhysicalChord
public import MeasurableChord

@[expose] public section

/-! Integrated physical response after analytic chord factorization.
The only restrictions on the direction family are geometric data with
common collars. Measurability of the regularized pairing is proved
directly on the physical body, before taking the pointwise limit. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval SchwartzMap

variable {R δ ε : ℝ} {K : Set ℂ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

theorem angular_response
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    (2 * (π:ℂ))⁻¹ * (∫ t in Ioo (-π) π,
      ∫ x, lineResponse K t (a t) (b t) (g t) x * rotatedProduct hh t f k x) =
      inner ℂ (k.toLp 2 (volume : Measure ℝ)) (f.toLp 2) -
        ∫ z in K, wigner h f k z.re z.im := by
  obtain ⟨_, _, hc₀⟩ := hc 0
  have hd := hc₀.width
  obtain ⟨C,hC⟩ := rotated_chordRamp_family R δ ε hh f k
  let μ := volume.restrict (Ioo (-π) π)
  let A := fun s => chordPair s K hh f k
  have hi : Integrable (fun _ : ℝ => C) μ := integrableOn_const
  have hm (s : ℝ) : AEStronglyMeasurable (A s) μ :=
    (measurable_chord_pair hk.measurableSet hh f k s).aestronglyMeasurable
  have hb (s : ℝ) (hs : s ∈ Ioc 0 δ) (t : ℝ) : ‖A s t‖ ≤ C := by
    obtain ⟨_, _, ht⟩ := hc t
    exact (norm_integral_le_integral_norm _).trans (hC ht s hs).2
  let L := fun t => ∫ x, lineResponse K t (a t) (b t) (g t) x * rotatedProduct hh t f k x
  have ht (t : ℝ) : Tendsto (fun s => A s t) (𝓝[>] 0) (𝓝 (L t)) := by
    obtain ⟨_, _, ht⟩ := hc t
    exact physical_line_limit ht hk (hp t) hh f k
  have hlim : Tendsto (fun s => ∫ t, A s t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, L t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) ?_
      hi (Eventually.of_forall ht)
    filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    exact Eventually.of_forall (hb s hs)
  have ht' := hlim.const_mul ((2 * (π:ℂ))⁻¹)
  refine tendsto_nhds_unique ht' ?_
  apply (tendsto_const_nhds.sub (poisson_rotated hk.measurableSet hk.measure_lt_top.ne hh f k)).congr'
  filter_upwards [Ioc_mem_nhdsGT hd] with s hs
  have hA : Integrable (A s) μ := hi.mono' (hm s) (Eventually.of_forall (hb s hs))
  let I := inner ℂ (k.toLp 2 (volume : Measure ℝ)) (f.toLp 2)
  have hI : Integrable (fun _ => I) μ := integrableOn_const
  have he (t : ℝ) : (2:ℂ)⁻¹ * ((2 * (π:ℂ))⁻¹ *
      ∫ x, chordRamp s K t x * rotatedProduct hh t f k x) =
      (2 * (π:ℂ))⁻¹ * (I - A s t) := by
    obtain ⟨_, _, ht⟩ := hc t
    exact physical_line_regularized ht hh f k hs
  rw [← integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul, integral_sub hI hA]
  have hconst : (∫ _ : ℝ, I ∂μ) = (2 * (π : ℂ)) * I := by
    unfold μ
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]),
      Complex.real_smul]
    push_cast
    ring
  rw [hconst]
  have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  change I - _ = _
  field_simp
  ring

#print axioms angular_response
end Wigner.Strip.Interior
