module
public import AnnularFactors
public import AnnularDegree
public import AnnularPath

@[expose] public section

/-!
# Two complex roots with multiplicity, before computing chord moments
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex 94-107 (blob 24243d13). The analytic hypothesis concerns
the entire closed annulus, including both rims.
-/
open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord
variable {r R : ℝ} {x : ℂ} {X Y : ℂ → ℂ}

/-- The two entries may coincide. The nonvanishing analytic factor
identifies the multiplicities, including for a double root. -/
def TwoRoots (r R : ℝ) (X : ℂ → ℂ) (x u v : ℂ) : Prop :=
  r < ‖u‖ ∧ ‖u‖ < R ∧ r < ‖v‖ ∧ ‖v‖ < R ∧
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ringRegion r R) ∧
      (∀ w ∈ ringRegion r R, Q w ≠ 0) ∧
      ∀ w ∈ ringRegion r R, ∀ᶠ z in 𝓝 w, X z - x = (z-u)*(z-v)*Q z

theorem TwoRoots.moment {u v : ℂ} (h : TwoRoots r R X x u v) (hr : 0 < r)
    (hY : DifferentiableOn ℂ Y (ringRegion r R)) (j : ℕ) :
    annulusMoment r R X Y j x = Y u ^ j + Y v ^ j := by
  obtain ⟨a,b,c,d,Q,hQ,hn,hf⟩ := h
  exact annulusMoment_of_factor hr ⟨a,b⟩ ⟨c,d⟩ hY hQ hn
    (fun w hw => hf w (boundary_ring (a.trans b).le hw)) j

set_option maxHeartbeats 1000000 in
theorem annular_count (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ (V : Set ℂ) (δ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < δ ∧
      ∀ {X : ℂ → ℂ}, AnalyticOnNhd ℂ X (ringRegion r R) →
        (∀ w ∈ rims r R, ‖X w - diskX w‖ ≤ δ) →
        ∀ x ∈ V, ∃ u v : ℂ, TwoRoots r R X x u v := by
  obtain ⟨V,δ,ho,hb,hi,hδ,roots,gap⟩ := disk_separation hr hr' hR
  refine ⟨V,δ,ho,hb,hi,hδ,?_⟩
  intro X hX hc x hx
  have hlt := hr'.trans hR
  have ha := interpolation_analytic hr hX
  have hn := interpolation_avoids (V := V) hδ hc (fun y hy => gap y (subset_closure hy))
  have hw : rims r R ⊆ ringRegion r R := fun _ h => boundary_ring hlt.le h
  let g (t : ℂ) := annulusMoment r R (interpolateX X t) (fun _ => 1) 1 x
  have hg : ContinuousOn g (ball 0 2) := by
    have hj := annulusMoment_analyticOnNhd hr.le (hr.trans hlt).le isOpen_ball ho
      (X := interpolateX X) (Y := fun _ _ => 1)
      (ha.mono (fun _ h => ⟨h.1,hw h.2⟩)) (fun _ _ => analyticAt_const) hn 1
    have hc : Continuous (fun t : ℂ => (t,x)) := continuous_id.prodMk continuous_const
    exact fun t ht => ((hj (t,x) ⟨ht,hx⟩).continuousAt.comp (f := fun s => (s,x))
      (hc.continuousAt (x := t))).continuousWithinAt
  have hs (t : ℂ) (ht : t ∈ ball (0:ℂ) 2) :=
    annular_factors (F := fun w => interpolateX X t w - x) hr hlt
      (fun w h => (ha.curry_right (x := t) w ⟨ht,h⟩).fun_sub analyticAt_const) (hn t ht x hx)
  have hi' (t : ℂ) (ht : t ∈ ball (0:ℂ) 2) : ∃ n : ℕ, g t = n := by
    obtain ⟨L,Q,hu,hQ,hne,hf⟩ := hs t ht
    exact ⟨L.length, annular_degree hr hlt hu hQ hne hf⟩
  have hz : g 0 = 2 := by
    obtain ⟨u,v,hp,hs',a,b,c,d⟩ := roots x (subset_closure hx)
    have e : interpolateX X 0 = diskX := by funext w; simp [interpolateX]
    unfold g
    rw [e]
    exact disk_count hr hp hs' ⟨a,b⟩ ⟨c,d⟩
  have h1 := count_constant hg hi' hz
  obtain ⟨L,Q,hu,hQ,hne,hf⟩ := hs 1 (by norm_num)
  have hd : g 1 = (L.length : ℂ) := annular_degree hr hlt hu hQ hne hf
  have hl : L.length = 2 := by exact_mod_cast hd.symm.trans h1
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp hl
  refine ⟨u,v,(hu u (by simp)).1,(hu u (by simp)).2,(hu v (by simp)).1,
    (hu v (by simp)).2,Q,hQ,hne,?_⟩
  intro w h
  filter_upwards [hf w h] with z hz'
  simpa [interpolateX] using hz'

#print axioms annular_count
end Wigner.Strip.Chord
