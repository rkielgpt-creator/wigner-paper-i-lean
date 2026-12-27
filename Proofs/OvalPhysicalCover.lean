module
public import OvalPhysicalPatch
public import OvalNormalizedRamp
public import OvalFrontierArcs

@[expose] public section

/-! Physical meaning of the glued chart. Projection endpoints and
transverse regular frontier arcs provide a cover in the normalized
coordinates, and the physical indicator is recovered almost everywhere. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock

variable {K : Set ℂ} {l u : ℝ → ℝ} {t x : ℝ}

theorem exists_normalizedPhysicalLevel (hx : x ∈ Ioo (l t) (u t)) :
    ∃ q ∈ Ioo (-1:ℝ) 1, normalizeProjection (l t) (u t) x = (q:ℂ) ∧
      normalizedPhysicalLevel l u t q = x := by
  let d := projectionHalfWidth (l t) (u t)
  have hd : 0 < d := by unfold d projectionHalfWidth; linarith [hx.1,hx.2]
  refine ⟨(x-(l t+u t)/2)/d,⟨?_,?_⟩,?_,?_⟩
  · apply (lt_div_iff₀ hd).mpr
    unfold d projectionHalfWidth
    linarith [hx.1]
  · apply (div_lt_iff₀ hd).mpr
    unfold d projectionHalfWidth
    linarith [hx.2]
  · unfold normalizeProjection d
    push_cast
    rfl
  · have he : u t-l t = 2*d := by unfold d projectionHalfWidth; ring
    rw [normalizedPhysicalLevel,he]
    field_simp
    unfold d projectionHalfWidth
    ring

/-- Exact recovery on every interior level. -/
theorem normalizedPhysicalChord_interior (hx : x ∈ Ioo (l t) (u t))
    (hcover : ∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈
      normalizedPatchUnion (normalizedPhysicalFactor K l u)) :
    chordSlice K t x = 2 * ((√((x-l t)*(u t-x)) : ℝ) : ℂ) *
      gluedChordFactor (normalizedPhysicalFactor K l u) (t,normalizeProjection (l t) (u t) x) := by
  obtain ⟨q,hq,he,hy⟩ := exists_normalizedPhysicalLevel hx
  have hpos := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hn : 2 * ((√((x-l t)*(u t-x)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [he,gluedChordFactor_real_agreement hq (hcover q ⟨hq.1.le,hq.2.le⟩),
    normalizedPhysicalFactor,hy,mul_div_cancel₀ _ hn]

/-- The real quotient uses the project indicator convention. Away from
the projection the physical integral vanishes, and the two singleton
levels do not affect the almost-everywhere statement. -/
theorem normalizedPhysicalChord_ae (_hlt : l t < u t)
    (hp : lineProjection t '' K = Icc (l t) (u t))
    (hcover : ∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈
      normalizedPatchUnion (normalizedPhysicalFactor K l u)) :
    chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator (fun x =>
      2 * ((√((x-l t)*(u t-x)) : ℝ) : ℂ) *
        gluedChordFactor (normalizedPhysicalFactor K l u) (t,normalizeProjection (l t) (u t) x)) := by
  filter_upwards [volume.ae_ne (l t),volume.ae_ne (u t)] with x hl hu
  by_cases hx : x ∈ Icc (l t) (u t)
  · have h : x ∈ Ioo (l t) (u t) := ⟨hx.1.lt_of_ne hl.symm,hx.2.lt_of_ne hu⟩
    rw [Set.indicator_of_mem (show x ∈ Ioc (l t) (u t) from ⟨h.1,h.2.le⟩)]
    exact normalizedPhysicalChord_interior h hcover
  · rw [Set.indicator_of_notMem (fun hm => hx (Ioc_subset_Icc_self hm))]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    exact Set.indicator_of_notMem (fun hm => hx (hp.subset ⟨ray t x y,hm,lineProjection_ray t x y⟩)) _

/-- The given endpoint germs come from the same physical projection.
The endpoint functions are thereby identified with the canonical infimum
and supremum on nearby real angles. The interior germs follow from
regular frontier arcs, without a separate transversality hypothesis. -/
theorem normalizedPhysicalCover_of_endpointGerms
    {A B : ℂ → ℂ} {g h : ℂ → ℂ → ℂ} {k m w : ℝ}
    (hk : IsCompact K) (hs : StrictConvex ℝ K)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ), P.RegularAt K r ∧ P.point r = z)
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, (A s).im = 0 ∧ (B s).im = 0 ∧ (A s).re < (B s).re ∧
      lineProjection s '' K = Icc (A s).re (B s).re)
    (ha : EndpointGerm K A B A g t k w) (hb : EndpointGerm K A B B h t m w)
    (hκ : 0 < k) (hμ : 0 < m) (hw : 0 < w) :
    (∃ a b : ℂ → ℂ, AnalyticAt ℂ a t ∧ AnalyticAt ℂ b t ∧
      ∀ᶠ s : ℝ in 𝓝 t, a s = (projectionLower K s:ℂ) ∧ b s = (projectionUpper K s:ℂ)) ∧
    (∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion
      (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K)) ∧
      (gluedChordFactor (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K))
        (t,q)).im = 0 ∧
      0 < (gluedChordFactor (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K))
        (t,q)).re) := by
  have he : ∀ᶠ s : ℝ in 𝓝 t,
      A s = (projectionLower K s:ℂ) ∧ B s = (projectionUpper K s:ℂ) ∧
      projectionLower K s < projectionUpper K s := by
    filter_upwards [hr] with s hR
    obtain ⟨hl,hu⟩ := projection_endpoints hR.2.2.2 hR.2.2.1.le
    rw [hl,hu]
    exact ⟨(Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hR.1)).symm,
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hR.2.1)).symm,hR.2.2.1⟩
  refine ⟨⟨A,B,hA,hB,he.mono fun _ hp => ⟨hp.1,hp.2.1⟩⟩,
    normalizedPhysicalCover hA hB he ha hb hκ hμ hw ?_⟩
  intro x hx
  have hp := hr.self_of_nhds
  obtain ⟨hl,hu⟩ := projection_endpoints hp.2.2.2 hp.2.2.1.le
  rw [hl,hu] at hx
  exact exists_interiorGerm_of_regular_frontier hk hs harc hA hB
    (hr.mono fun _ hy => ⟨hy.1,hy.2.1⟩) hp.2.2.2 hx

#print axioms exists_normalizedPhysicalLevel
#print axioms normalizedPhysicalChord_interior
#print axioms normalizedPhysicalChord_ae
#print axioms normalizedPhysicalCover_of_endpointGerms
end Wigner.Oval
