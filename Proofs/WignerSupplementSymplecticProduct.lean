module
public import WignerSupplementSymplecticCayleyChart
public import WignerSupplementProductWindows

@[expose] public section

/-!
Turn the analytic group product theorem of Supplement 5.1 into the
symplectic scalar principle used in Supplement 5.2. In particular the
actual matrix curves need only be symplectic on a neighborhood of zero.
-/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Filter Matrix Set Metric
open scoped Topology Matrix.Norms.Operator ContDiff

variable {d : ℕ}

/-- Extend a symplectic matrix germ to a continuous group-valued curve.
The extension agrees as matrices in a full neighborhood of zero. -/
theorem spCurve_of_matrix {X : ℝ → Mat d} (ha : AnalyticAt ℝ X 0)
    (hx : X 0 = 1) (hs : ∀ᶠ t in 𝓝 0, X t ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ F : ℝ → SpGroup d, PaperAnalyticGroupCurveDot (spAnalyticChart d) F ∧
      (fun t => (F t).val) =ᶠ[𝓝 0] X := by
  let g := fun t => spImage (X t)
  have hv : (fun t => (g t).val) =ᶠ[𝓝 0] X :=
    hs.mono fun _ ht => spImage_val ht
  have h₀ : g 0 = 1 := Subtype.ext (hv.self_of_nhds.trans hx)
  have hchart : AnalyticAt ℝ (fun t => (spAnalyticChart d).chart (g t)) 0 := by
    apply spCoordinates_analytic (F := g) (ha.congr hv.symm)
    rw [h₀]
    exact spChart_one_mem d
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (ha.eventually_continuousAt.and hs)
  have hmem (t : ℝ) (ht : t ∈ Icc (-R) R) : t ∈ closedBall (0 : ℝ) R := by
    simpa [mem_closedBall,Real.dist_eq] using abs_le.mpr ht
  have hc : ContinuousOn g (Icc (-R) R) :=
    spImage_continuousOn (F := X)
      (fun t ht => (h (hmem t ht)).1.continuousWithinAt)
      (fun t ht => (h (hmem t ht)).2)
  obtain ⟨F,hF,he⟩ :=
    paperAnalyticCurve_continuous_extension_dot (spAnalyticChart d) g R hR h₀ hc hchart
  refine ⟨F,hF,?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℝ) hR,hv] with t ht hval
  rw [he t (by simpa [mem_closedBall,Real.dist_eq] using ht)]
  exact hval

theorem spProduct_germ {X Y : ℝ → Mat d} {F H : ℝ → SpGroup d}
    (hF : (fun t => (F t).val) =ᶠ[𝓝 0] X)
    (hH : (fun t => (H t).val) =ᶠ[𝓝 0] Y) :
    (fun z : ℝ × ℝ => spImage (Y z.2 * X z.1 * Y z.2)) =ᶠ[𝓝 0]
      (fun z => H z.2 * F z.1 * H z.2) := by
  have ht : Tendsto Prod.fst (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := continuous_fst.tendsto 0
  have hu : Tendsto Prod.snd (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ)) := continuous_snd.tendsto 0
  filter_upwards [ht.eventually hF,hu.eventually hH] with z hz hw
  rw [←hz,←hw]
  let A := H z.2 * F z.1 * H z.2
  exact Subtype.ext (spImage_val A.property)

/-- No separate scalar principle for the symplectic group is necessary.
The general product estimate at this one explicit analytic chart suffices. -/
theorem spProductScalar_of_groupProduct
    (h : GeneralAnalyticGroupProductScalarPrincipleDot (spAnalyticChart d) Measure.haar) :
    GeneralSymplecticProductScalarPrincipleDot d := by
  intro X Y hX hY hx hy hs ht
  obtain ⟨F,hF,hFX⟩ := spCurve_of_matrix hX hx hs
  obtain ⟨H,hH,hHY⟩ := spCurve_of_matrix hY hy ht
  obtain ⟨S,T,_,_,hST,_,hprod,_⟩ := h inferInstance F H hF hH
  let g := fun z : ℝ × ℝ => H z.2 * F z.1 * H z.2
  have hg : Continuous g :=
    ((hH.continuous.comp continuous_snd).mul (hF.continuous.comp continuous_fst)).mul
      (hH.continuous.comp continuous_snd)
  have h₀ : g 0 = 1 := by simp [g,hF.identity,hH.identity]
  exact ⟨1,one_pos,productScalarOnCompactWindow hST hg h₀ (spWindow_compact d 1)
    (spWindow_haar d one_pos).1 (spProduct_germ hFX hHY) hprod⟩

/-- Both scale orders of the physical argument compare with the actual
Cayley products. The second order exchanges the matrices before taking
the half-curve. -/
theorem both_sp_comparisons_of_groupProduct {P Q : Mat d}
    (hp : P.IsSymm) (hq : Q.IsSymm)
    (h : GeneralAnalyticGroupProductScalarPrincipleDot (spAnalyticChart d) Measure.haar) :
    GeneralSpScalarInputDot P Q ∧ GeneralSpScalarInputDot Q P := by
  have hs := spProductScalar_of_groupProduct h
  exact ⟨general_sp_scalar_of_analytic_product_dot P Q hp hq hs,
    general_sp_scalar_of_analytic_product_dot Q P hq hp hs⟩

#print axioms spCurve_of_matrix
#print axioms spProduct_germ
#print axioms spProductScalar_of_groupProduct
#print axioms both_sp_comparisons_of_groupProduct
end Flandrin.Graph
