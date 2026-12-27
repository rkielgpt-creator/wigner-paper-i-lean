module
public import ChordPowerSums

@[expose] public section

/-!
# Annular degree from a finite factorization

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's argument in `research/manuscript/planar/strip.tex`, lines 94-107
(blob 24243d1395d2927634c1c8603ba6aa327a9ba46d). Each linear factor
contributes one, even when several factors have the same root.
-/

open Set Metric
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

private def addPoles (g : ℂ → ℂ) (L : List ℂ) : ℂ → ℂ :=
  L.foldr (fun u f w => f w + (w - u)⁻¹) g

private lemma addPoles_cons (g : ℂ → ℂ) (u : ℂ) (L : List ℂ) :
    addPoles g (u :: L) = fun w => addPoles g L w + (w - u)⁻¹ := rfl

private lemma factor_deriv {Q : ℂ → ℂ} {w : ℂ} {L : List ℂ}
    (hd : DifferentiableAt ℂ Q w) (hn : Q w ≠ 0) (hu : ∀ u ∈ L, w ≠ u) :
    let F := fun z => (L.map (fun u => z - u)).prod * Q z
    F w ≠ 0 ∧ HasDerivAt F (addPoles (fun z => deriv Q z / Q z) L w * F w) w := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul, addPoles, List.foldr_nil, div_mul_cancel₀ _ hn]
    exact ⟨hn, hd.hasDerivAt⟩
  | cons u L ih =>
    obtain ⟨hne, hder⟩ := ih (fun v hv => hu v (List.mem_cons_of_mem u hv))
    have hwu := sub_ne_zero.mpr (hu u List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, mul_assoc, addPoles_cons]
    refine ⟨mul_ne_zero hwu hne, ?_⟩
    convert ((hasDerivAt_id' w).sub_const u).mul hder using 1
    field_simp
    ring

private lemma addPoles_degree {r R : ℝ} {g : ℂ → ℂ} {L : List ℂ}
    (hr : 0 < r) (hlt : r < R) (ha : AnalyticOnNhd ℂ g (ringRegion r R))
    (hu : ∀ u ∈ L, r < ‖u‖ ∧ ‖u‖ < R) :
    ContinuousOn (addPoles g L) (sphere 0 r ∪ sphere 0 R) ∧
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (circleIntegral (addPoles g L) 0 R - circleIntegral (addPoles g L) 0 r) =
          (L.length : ℂ) := by
  induction L with
  | nil =>
    refine ⟨ha.continuousOn.mono (fun _ hw => boundary_ring hlt.le hw), ?_⟩
    have he : circleIntegral g 0 R = circleIntegral g 0 r := by
      apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        hr hlt.le countable_empty ha.continuousOn
      intro w hw
      exact (ha w ⟨ball_subset_closedBall hw.1.1,
        fun h => hw.1.2 (ball_subset_closedBall h)⟩).differentiableAt
    simp [addPoles, he]
  | cons u L ih =>
    obtain ⟨hc, hdeg⟩ := ih (fun v hv => hu v (List.mem_cons_of_mem u hv))
    have hu' := hu u List.mem_cons_self
    let p := fun w => (w - u)⁻¹
    have hp : ContinuousOn p (sphere 0 r ∪ sphere 0 R) :=
      (continuousOn_id.sub continuousOn_const).inv₀
        (fun _ hw => sub_ne_zero.mpr (boundary_ne hu' hw))
    have hres : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (circleIntegral p 0 R - circleIntegral p 0 r) = 1 := by
      simpa only [add_zero] using
        two_pole_sum hr hu' hu' p (fun _ => 0) (differentiableOn_const 0) 1 0 (by simp [p])
    refine ⟨hc.add hp, ?_⟩
    have hR := (hr.trans hlt).le
    rw [addPoles_cons, circleIntegral.integral_add
          ((hc.mono subset_union_right).circleIntegrable hR)
          ((hp.mono subset_union_right).circleIntegrable hR),
        circleIntegral.integral_add ((hc.mono subset_union_left).circleIntegrable hr.le)
          ((hp.mono subset_union_left).circleIntegrable hr.le),
        add_sub_add_comm, smul_add, hdeg, hres, List.length_cons, Nat.cast_add, Nat.cast_one]

/-- The normalized logarithmic derivative counts all listed roots with multiplicity.
Only local factorizations on the closed annulus are required. -/
theorem annular_degree {r R : ℝ} {X Q : ℂ → ℂ} {x : ℂ} {L : List ℂ}
    (hr : 0 < r) (hlt : r < R) (hu : ∀ u ∈ L, r < ‖u‖ ∧ ‖u‖ < R)
    (ha : AnalyticOnNhd ℂ Q (ringRegion r R)) (hn : ∀ w ∈ ringRegion r R, Q w ≠ 0)
    (hf : ∀ w ∈ ringRegion r R, ∀ᶠ z in 𝓝 w, X z - x = (L.map (fun u => z - u)).prod * Q z) :
    annulusMoment r R X (fun _ => 1) 1 x = (L.length : ℂ) := by
  let g := fun w => deriv Q w / Q w
  have hg : AnalyticOnNhd ℂ g (ringRegion r R) := ha.deriv.div ha hn
  have he : EqOn (momentIntegrand X (fun _ => 1) 1 x) (addPoles g L)
      (sphere 0 r ∪ sphere 0 R) := by
    intro w hw
    have h := boundary_ring hlt.le hw
    obtain ⟨hne, hd⟩ := factor_deriv (ha w h).differentiableAt (hn w h)
      (L := L) (fun u hu' => boundary_ne (hu u hu') hw)
    have hx := (hd.add_const x).congr_of_eventuallyEq (f₁ := X)
      ((hf w h).mono fun _ hz => sub_eq_iff_eq_add.mp hz)
    rw [momentIntegrand, hx.deriv, (hf w h).self_of_nhds, one_pow, one_mul,
      mul_div_cancel_right₀ _ hne]
  rw [annulusMoment, circleIntegral.integral_congr (hr.trans hlt).le (he.mono subset_union_right),
    circleIntegral.integral_congr hr.le (he.mono subset_union_left)]
  exact (addPoles_degree hr hlt hg hu).2

#print axioms annular_degree

end Wigner.Strip.Chord
