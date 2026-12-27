module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import ChordPowerSums

@[expose] public section

/-!
# Removing all zeros from a closed annulus

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's annular root argument in `research/manuscript/planar/strip.tex`,
blob 24243d1395d2927634c1c8603ba6aa327a9ba46d, lines 94-107.
The list retains multiplicity. Its length is left to the contour calculation.
-/

open Set Filter Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

variable {r R : ℝ} {F : ℂ → ℂ}

/-- Local vanishing would propagate along a radius to the inner circle. -/
private lemma annular_not_locally_zero (hr : 0 < r) (hlt : r < R)
    (ha : AnalyticOnNhd ℂ F (ringRegion r R))
    (hn : ∀ w ∈ sphere (0:ℂ) r ∪ sphere 0 R, F w ≠ 0)
    {w : ℂ} (hw : w ∈ ringRegion r R) : ¬ ∀ᶠ z in 𝓝 w, F z = 0 := by
  have hw' : ‖w‖ ≤ R ∧ r ≤ ‖w‖ := by simpa [ringRegion] using hw
  have hpos := hr.trans_le hw'.2
  let ray : ℝ → ℂ := fun t => (t / ‖w‖) • w
  have hnorm (t : ℝ) (ht : r ≤ t) : ‖ray t‖ = t := by
    rw [show ray t = (t / ‖w‖) • w from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (hr.trans_le ht) hpos), div_mul_cancel₀ _ hpos.ne']
  have hsub : ray '' Icc r R ⊆ ringRegion r R := by
    rintro _ ⟨t, ht, rfl⟩
    simp [ringRegion, hnorm t ht.1, ht.1, ht.2]
  have hconn : IsPreconnected (ray '' Icc r R) :=
    isPreconnected_Icc.image _ ((continuous_id.div_const _).smul continuous_const).continuousOn
  have hwmem : w ∈ ray '' Icc r R :=
    ⟨‖w‖, ⟨hw'.2, hw'.1⟩, by simp only [ray, div_self hpos.ne', one_smul]⟩
  intro hz
  have he := (ha.mono hsub).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hwmem hz
  exact hn (ray r) (Or.inl (by simp [hnorm r le_rfl])) (he ⟨r, left_mem_Icc.mpr hlt.le, rfl⟩)

/-- Divide out the order at each possible zero. The iterated divided
difference gives an analytic quotient even at the removed zero. -/
private lemma factor_finite_zeros (hr : 0 < r) (hlt : r < R)
    (S : Set ℂ) (hs : S.Finite) (hi : ∀ u ∈ S, r < ‖u‖ ∧ ‖u‖ < R)
    (ha : AnalyticOnNhd ℂ F (ringRegion r R))
    (hn : ∀ w ∈ sphere (0:ℂ) r ∪ sphere 0 R, F w ≠ 0)
    (hz : ∀ w ∈ ringRegion r R, F w = 0 → w ∈ S) :
    ∃ (L : List ℂ) (Q : ℂ → ℂ), (∀ u ∈ L, r < ‖u‖ ∧ ‖u‖ < R) ∧
      AnalyticOnNhd ℂ Q (ringRegion r R) ∧ (∀ w ∈ ringRegion r R, Q w ≠ 0) ∧
      ∀ z, F z = (L.map (fun u => z-u)).prod * Q z := by
  induction S, hs using Set.Finite.induction_on generalizing F with
  | empty =>
    exact ⟨[], F, by simp, ha, fun w hw h => hz w hw h, by simp⟩
  | @insert u S _ _ ih =>
    have hu := hi u (mem_insert u S)
    have hw : u ∈ ringRegion r R := mem_of_mem_nhds (ring_nhds hu)
    obtain ⟨p, hp⟩ := ha u hw
    have hp' : p ≠ 0 := fun h => annular_not_locally_zero hr hlt ha hn hw (hp.locally_zero_iff.mpr h)
    let G := (dslope · u)^[p.order] F
    have hG : AnalyticOnNhd ℂ G (ringRegion r R) := ha.iterate_dslope u p.order
    have hGu : G u ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp'
    have he (z : ℂ) : F z = (z-u) ^ p.order * G z := hp.eq_pow_order_mul_iterate_dslope z
    have hzero (z : ℂ) (h : G z = 0) : F z = 0 := by rw [he, h, mul_zero]
    have hn' (z : ℂ) (h : z ∈ sphere (0:ℂ) r ∪ sphere 0 R) : G z ≠ 0 :=
      fun h' => hn z h (hzero z h')
    have hz' (z : ℂ) (h : z ∈ ringRegion r R) (h' : G z = 0) : z ∈ S := by
      refine (mem_insert_iff.mp (hz z h (hzero z h'))).resolve_left ?_
      rintro rfl
      exact hGu h'
    obtain ⟨L, Q, hL, hQ, hQn, hprod⟩ :=
      ih (fun v hv => hi v (mem_insert_of_mem u hv)) hG hn' hz'
    refine ⟨List.replicate p.order u ++ L, Q, ?_, hQ, hQn, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rwa [(List.mem_replicate.mp hv).2]
      · exact hL v hv
    · intro z
      rw [he z, hprod z, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, mul_assoc]

/-- Boundary nonvanishing and analyticity near the closed annulus suffice
for a finite factorization, with repeated entries for multiple roots. -/
theorem annular_factors (hr : 0 < r) (hlt : r < R)
    (ha : AnalyticOnNhd ℂ F (ringRegion r R))
    (hn : ∀ w ∈ sphere (0:ℂ) r ∪ sphere 0 R, F w ≠ 0) :
    ∃ (L : List ℂ) (Q : ℂ → ℂ), (∀ u ∈ L, r < ‖u‖ ∧ ‖u‖ < R) ∧
      AnalyticOnNhd ℂ Q (ringRegion r R) ∧ (∀ w ∈ ringRegion r R, Q w ≠ 0) ∧
      ∀ w ∈ ringRegion r R, ∀ᶠ z in 𝓝 w, F z = (L.map (fun u => z-u)).prod * Q z := by
  have hc : IsCompact (ringRegion r R) := (isCompact_closedBall _ _).diff isOpen_ball
  have hd : {z | F z ≠ 0} ∈ codiscreteWithin (ringRegion r R) := by
    apply eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
    intro w hw
    have h := (ha w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (annular_not_locally_zero hr hlt ha hn hw)
    exact h.mono fun _ h _ => h
  have hs := hc.finite_sdiff_of_mem_codiscreteWithin hd
  have hi (u : ℂ) (hu : u ∈ ringRegion r R \ {z | F z ≠ 0}) : r < ‖u‖ ∧ ‖u‖ < R := by
    have h : ‖u‖ ≤ R ∧ r ≤ ‖u‖ := by simpa [ringRegion] using hu.1
    exact ⟨h.2.lt_of_ne (fun he => hu.2 (hn u (Or.inl (by simp [he])))),
      h.1.lt_of_ne (fun he => hu.2 (hn u (Or.inr (by simp [he]))))⟩
  obtain ⟨L, Q, hL, hQ, hQn, hf⟩ :=
    factor_finite_zeros hr hlt _ hs hi ha hn (fun _ h e => ⟨h, fun ne => ne e⟩)
  exact ⟨L, Q, hL, hQ, hQn, fun _ _ => Eventually.of_forall hf⟩

#print axioms annular_factors

end Wigner.Strip.Chord
