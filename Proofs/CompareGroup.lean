module
public import CompareTransfer

@[expose] public section

/-! The actual real symplectic group, with Borel Haar measure and
compact neighborhoods specified by the ambient matrix norm. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ}

abbrev SpGroup (d : ℕ) := ↥(Matrix.symplecticGroup (Fin d) ℝ)

theorem sp_closed (d : ℕ) : Topology.IsClosedEmbedding (Subtype.val : SpGroup d → Mat d) := by
  apply IsClosed.isClosedEmbedding_subtypeVal
  change IsClosed {A : Mat d | A * J (Fin d) ℝ * Aᵀ = J (Fin d) ℝ}
  exact isClosed_eq ((continuous_id.mul continuous_const).mul continuous_id.matrix_transpose)
    continuous_const

scoped instance spBorel (d : ℕ) : MeasurableSpace (SpGroup d) := borel _
scoped instance spBorelSpace (d : ℕ) : BorelSpace (SpGroup d) := ⟨rfl⟩
scoped instance spCountable (d : ℕ) : SecondCountableTopology (SpGroup d) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (JIx d → JIx d → ℝ))
  exact (sp_closed d).isEmbedding.secondCountableTopology
scoped instance spLocallyCompact (d : ℕ) : LocallyCompactSpace (SpGroup d) := by
  let : LocallyCompactSpace (Mat d) :=
    inferInstanceAs (LocallyCompactSpace (JIx d → JIx d → ℝ))
  exact (sp_closed d).locallyCompactSpace
scoped instance spTopological (d : ℕ) : IsTopologicalGroup (SpGroup d) where
  continuous_inv := by
    have h : Continuous (fun S : SpGroup d => -J (Fin d) ℝ * S.valᵀ * J (Fin d) ℝ) :=
      (continuous_const.mul continuous_subtypeVal.matrix_transpose).mul continuous_const
    exact h.subtype_mk (fun S => (S⁻¹).property)

def spWindow (d : ℕ) (ρ : ℝ) : Set (SpGroup d) := Subtype.val ⁻¹' closedBall 1 ρ

theorem spWindow_compact (d : ℕ) (ρ : ℝ) : IsCompact (spWindow d ρ) :=
  (sp_closed d).isCompact_preimage (isCompact_closedBall _ _)

private theorem positive_pullback {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MetricSpace E] (μ : Measure X) [μ.IsOpenPosMeasure] (f : X → E) (hf : Continuous f)
    (a : X) {ρ : ℝ} (h : 0 < ρ) : 0 < μ (f ⁻¹' closedBall (f a) ρ) := by
  have ho : IsOpen (f ⁻¹' ball (f a) ρ) := isOpen_ball.preimage hf
  have hn : (f ⁻¹' ball (f a) ρ).Nonempty := ⟨a,mem_ball_self h⟩
  exact (ho.measure_pos μ hn).trans_le (measure_mono (preimage_mono ball_subset_closedBall))

theorem spWindow_pos (μ : Measure (SpGroup d)) [hμ : μ.IsOpenPosMeasure]
    {ρ : ℝ} (h : 0 < ρ) : 0 < μ (spWindow d ρ) :=
  @positive_pullback (SpGroup d) (Mat d) _ _ _ μ hμ
    (Subtype.val : SpGroup d → Mat d) continuous_subtypeVal 1 ρ h

theorem spWindow_haar (d : ℕ) {ρ : ℝ} (h : 0 < ρ) :
    Measure.haar (spWindow d ρ) ≠ 0 ∧ Measure.haar (spWindow d ρ) ≠ ∞ :=
  ⟨ne_of_gt (spWindow_pos Measure.haar h), (spWindow_compact d ρ).measure_ne_top⟩

#print axioms spWindow_haar
end Flandrin.Graph
