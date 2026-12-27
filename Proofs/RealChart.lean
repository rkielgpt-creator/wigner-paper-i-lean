module
public import InteriorFormula

@[expose] public section

/-!
Real continuity of the continued interior response on a closed strip.
The local statement permits different complex neighborhoods at each direction.
Only agreement inside each spatial chart is required.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set Filter Topology

variable {U V : Set ℂ} {g : ℂ → ℂ → ℂ} {a b : ℂ → ℂ}
    {A B : ℝ → ℝ} {R : ℝ}

/-- Restrict a joint analytic chart to real directions and real positions.
This includes the strip edges and any chord endpoints in the strip. -/
theorem interiorF_continuousOn_real (hU : IsOpen U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (ma : MapsTo a U V) (mb : MapsTo b U V)
    (ht : ∀ t : ℝ, (t : ℂ) ∈ U) (hx : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ V)
    (ea : ∀ t : ℝ, a t = ↑(A t)) (eb : ∀ t : ℝ, b t = ↑(B t)) :
    ContinuousOn (fun p : ℝ × ℝ => interiorF (g p.1) (A p.1) (B p.1) p.2)
      {p | |p.2| ≤ R} := by
  have hc : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) := by fun_prop
  refine ((interiorF_joint hU ho hV hg ha hb ma mb).continuousOn.comp hc.continuousOn
    (s := {p | |p.2| ≤ R}) (fun p hp => ⟨ht p.1, hx p.2 hp⟩)).congr ?_
  intro p _
  simp only [Function.comp_apply, ea, eb]

/-- Values of a spatial profile off the open convex chart have no effect on
the continued expression there. Both differentiations are local. -/
theorem interiorF_congr_on {f k : ℂ → ℂ} {u v z : ℂ}
    (ho : IsOpen V) (hV : Convex ℝ V) (hu : u ∈ V) (hv : v ∈ V) (hz : z ∈ V)
    (he : EqOn f k V) : interiorF f u v z = interiorF k u v z := by
  have h : halfHilbert f u v =ᶠ[𝓝 z] halfHilbert k u v := by
    filter_upwards [ho.mem_nhds hz] with x hx
    have hc : correction f u v x = correction k u v x := by
      apply intervalIntegral.integral_congr
      intro y hy
      apply congrArg (weight y * ·)
      apply intervalIntegral.integral_congr
      intro s hs
      exact (he.eventuallyEq_of_mem
        (ho.mem_nhds (seg_mem hV hx (point_mem hV hu hv hy) hs))).deriv_eq
    rw [halfHilbert, halfHilbert, hc, he hx]
  rw [interiorF, interiorF, h.deriv_eq]

/-- Direction-local extensions suffice. On nearby real directions the
spatial extension agrees with the given profile on the local chart. -/
theorem interiorF_continuousOn_local {G : ℝ → ℂ → ℂ}
    (charts : ∀ t : ℝ, ∃ (U V : Set ℂ) (g : ℂ → ℂ → ℂ) (a b : ℂ → ℂ),
      IsOpen U ∧ IsOpen V ∧ Convex ℝ V ∧
      AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V) ∧
      AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧ MapsTo a U V ∧ MapsTo b U V ∧
      (t : ℂ) ∈ U ∧ (∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ V) ∧
      ∀ᶠ s : ℝ in 𝓝 t, EqOn (g s) (G s) V ∧ a s = ↑(A s) ∧ b s = ↑(B s)) :
    ContinuousOn (fun p : ℝ × ℝ => interiorF (G p.1) (A p.1) (B p.1) p.2)
      {p | |p.2| ≤ R} := by
  intro p hp
  obtain ⟨U,V,g,a,b,hU,ho,hV,hg,ha,hb,ma,mb,ht,hx,he⟩ := charts p.1
  have hc : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) := by fun_prop
  have hf := (interiorF_joint hU ho hV hg ha hb ma mb
    ((p.1 : ℂ), (p.2 : ℂ)) ⟨ht, hx p.2 hp⟩).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (hf.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) hc.continuousAt).congr
  have ht' : ContinuousAt (fun q : ℝ × ℝ => (q.1 : ℂ)) p := by fun_prop
  have hx' : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ)) p := by fun_prop
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually he,
    ht'.preimage_mem_nhds (hU.mem_nhds ht),
    hx'.preimage_mem_nhds (ho.mem_nhds (hx p.2 hp))] with q hq hu hv
  simp only [Function.comp_apply, ← hq.2.1, ← hq.2.2]
  exact interiorF_congr_on ho hV (ma hu) (mb hu) hv hq.1

#print axioms interiorF_continuousOn_real
#print axioms interiorF_congr_on
#print axioms interiorF_continuousOn_local

end Wigner.Strip.Interior
