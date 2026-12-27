module
public import OvalPhysicalCover
public import OvalRegularContacts

@[expose] public section

/-! The canonical cover from regular analytic frontier arcs with nonzero
turning. No endpoint contacts or transverse intersections are supplied. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology

theorem normalizedPhysicalCover_of_regular_frontier {K : Set ℂ}
    (hk : IsCompact K) (hs : StrictConvex ℝ K) (hint : (interior K).Nonempty)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0) (t : ℝ) :
    (∃ a b : ℂ → ℂ, AnalyticAt ℂ a t ∧ AnalyticAt ℂ b t ∧
      ∀ᶠ s : ℝ in 𝓝 t, a s = (projectionLower K s:ℂ) ∧ b s = (projectionUpper K s:ℂ)) ∧
    (∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion
      (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K)) ∧
      (gluedChordFactor (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K))
        (t,q)).im = 0 ∧
      0 < (gluedChordFactor (normalizedPhysicalFactor K (projectionLower K) (projectionUpper K))
        (t,q)).re) := by
  obtain ⟨A,B,g,h,k,l,w,hA,hB,hk',hl,hw,_,hr,ha,hb⟩ :=
    exists_endpointGerms_of_regular_frontier hk hs hint harc t
  refine normalizedPhysicalCover_of_endpointGerms hk hs ?_ hA hB hr ha hb hl hk' hw
  intro z hz
  obtain ⟨P,r,hP,he,_⟩ := harc z hz
  exact ⟨P,r,hP,he⟩

#print axioms normalizedPhysicalCover_of_regular_frontier
end Wigner.Oval
