module
public import PhysicalEndpoint
public import PhaseReflection

@[expose] public section

/-!
# Physical Hermite entries of the cosine mask
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team for the bounded planar
team's strip.tex 337-363 at 735b4bc4. Uses Account 5's Hermite system and
radial shape, and the team's reflection and Weyl estimates.
-/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real MeasureTheory Filter Topology Wigner.Fock Wigner.Walk Wigner.Strip.Interior
open scoped ComplexConjugate

private theorem conj_shape (k : ℕ) : conj '' shape k = shape k := by
  have iff (z : ℂ) : conj z ∈ shape k ↔ z ∈ shape k := by
    simp only [shape, Set.mem_ofPred_eq, Complex.norm_conj, radius, Complex.arg_conj]
    split
    · rename_i h
      rw [h]
    · rw [mul_neg, cos_neg]
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact (iff w).mpr hw,
    fun hz => ⟨conj z, (iff z).mpr hz, starRingEnd_self_apply z⟩⟩

private theorem hermite_fixed {h : ℝ} (hh : 0 < h) (k : ℕ) :
    waveConj (hermiteLp hh k) = hermiteLp hh k := by
  apply Lp.ext
  filter_upwards [waveConj_ae (hermiteLp hh k), (hermite_memLp hh k).coeFn_toLp] with x hx he
  change hermiteLp hh k x = hermite h k x at he
  rw [hx, he, hermite_real]

set_option maxHeartbeats 1200000 in
/-- The signed real projection retains the entire off-diagonal entry. -/
theorem shape_entry {k : ℕ} (hc : IsCompact (shape k)) (hh : 0 < (k:ℝ)⁻¹) (n m : ℕ) :
    inner ℂ (hermiteLp hh m) (localization hh hc (hermiteLp hh n)) =
      ((∫ z in shape k, entry k n m z : ℝ) : ℂ) := by
  have hreal := waveConj_inner (hermiteLp hh m) (localization hh hc (hermiteLp hh n))
  rw [← localization_reflected hh hc, hermite_fixed, hermite_fixed] at hreal
  have hsame {S T : Set ℂ} (hs : IsCompact S) (ht : IsCompact T) (e : S = T) :
      localization hh hs = localization hh ht := by subst T; rfl
  rw [hsame _ hc (conj_shape k)] at hreal
  have hi := ((wignerLp_continuous hh (hermiteLp hh n) (hermiteLp hh m)).continuousOn
    (s := shape k)).integrableOn_compact (μ := volume) hc
  have hr := integral_re hi
  simp only [RCLike.re_to_complex] at hr
  rw [← Complex.conj_eq_iff_re.mp hreal.symm, localization_inner, ← hr]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg Complex.re (wigner_ae (k:ℝ)⁻¹ z.re z.im (hermite_memLp hh n).coeFn_toLp
    (hermite_memLp hh m).coeFn_toLp)

theorem endpoint_high_hs {k : ℕ} (hk : 1 ≤ k) (hc : IsCompact (shape k)) :
    |1 - ∫ z in shape k, entry k k k z| ≤
      1 + √((2*π*(k:ℝ)⁻¹)⁻¹ * volume.real (shape k)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hh := inv_pos.mpr hk'
  have h := (compact_of_hsSq _ _ (by positivity) (localization_hsSq hh hc)).2
  have hm := norm_inner_le_norm (𝕜 := ℂ) (hermiteLp hh k) (localization hh hc (hermiteLp hh k))
  rw [shape_entry, Complex.norm_real, Real.norm_eq_abs,
    (hermiteLp_orthonormal hh).norm_eq_one, one_mul] at hm
  have ha := (localization hh hc).le_opNorm (hermiteLp hh k)
  rw [(hermiteLp_orthonormal hh).norm_eq_one, mul_one] at ha
  exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hm.trans (ha.trans h)) _)

#print axioms shape_entry
#print axioms endpoint_high_hs
end Wigner.Strip.Endpoint
