module
public import SupplementGraphStripKernel
public import CompareMask

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff ENNReal

structure StripData (P Q : Mat d) (π : Mat d → Lift d) (δ r : ℝ) : Prop where
  strong : ∀ v, Continuous (fun S => π S v)
  window : ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ y : ℝ, |y| ≤ r →
      stripCurve P Q u y ∈ closedBall (1:Mat d) δ ∧
      stripCurve P Q u y ∈ Matrix.symplecticGroup (Fin d) ℝ ∧
      AnalyticAt ℝ (Function.uncurry (stripCurve P Q)) (u,y) ∧
      ContDiffAt ℝ ∞ (Function.uncurry (stripAmplitude P Q)) (u,y) ∧
      (u.1 ≠ 0 → good P Q y (u.2/u.1) ∧ physical (mix P Q (u.2/u.1) y) =
        (chartLift (stripCurve P Q u y)).trans (physical ((u.2/u.1) • P))) ∧
      π (stripCurve P Q u y) = chartLift (stripCurve P Q u y) ∧
      ∀ S ∈ closedBall (1:Mat d) δ, S ∈ Matrix.symplecticGroup (Fin d) ℝ →
        π (S * stripCurve P Q u y) = (chartLift (stripCurve P Q u y)).trans (π S)

variable {P Q : Mat d} {u : ℝ × ℝ} {r δ : ℝ} {π : Mat d → Lift d}

theorem strip_data (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm) :
    ∃ (π : Mat d → Lift d) (ρ : ℝ), 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ∃ r : ℝ, 0 < r ∧ StripData P Q π δ r := by
  obtain ⟨π,ρ,hρ,hπ,he,hm⟩ := chart_product_window hd
  refine ⟨π,ρ,hρ,fun δ hδ h₀ => ?_⟩
  let V := {S : Mat d | S ∈ closedBall (1:Mat d) δ ∧
    (S ∈ Matrix.symplecticGroup (Fin d) ℝ → π S = chartLift S)}
  have hv : V ∈ 𝓝 1 := (Eventually.and (closedBall_mem_nhds 1 hδ) he)
  obtain ⟨r,hr,hw⟩ := strip_lift hd hp hq hv
  refine ⟨r,hr,hπ,?_⟩
  intro u hu y hy
  obtain ⟨⟨hb,he'⟩,hs,ha,hc,hf⟩ := hw u hu y hy
  refine ⟨hb,hs,ha,hc,hf,he' hs,fun S hS hT => ?_⟩
  rw [hm S (closedBall_subset_closedBall h₀ hS) hT _ (closedBall_subset_closedBall h₀ hb) hs,
    he' hs]

theorem StripData.orbit (h : StripData P Q π δ r) (hu : u ∈ sphere (0:ℝ × ℝ) 1)
    (v : PhysicalH d) : ContinuousOn (stripOrbit P Q u v) (Icc (-r) r) := by
  have hc : ContinuousOn (stripCurve P Q u) (Icc (-r) r) := by
    intro y hy
    have ha := (h.window u hu y (abs_le.mpr hy)).2.2.1.continuousAt
    exact (ha.comp (f := fun t : ℝ => (u,t)) (x := y)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  apply ((h.strong v).comp_continuousOn hc).congr
  intro y hy
  change chartLift (stripCurve P Q u y) v = π (stripCurve P Q u y) v
  rw [(h.window u hu y (abs_le.mpr hy)).2.2.2.2.2.1]

#print axioms strip_data
end Flandrin.Graph
