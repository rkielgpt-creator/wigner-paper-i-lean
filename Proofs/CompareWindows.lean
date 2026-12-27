module
public import CompareGroup

@[expose] public section

/-! Fixed Haar neighborhoods for local translations. The total map
`spImage` agrees with its matrix argument on the symplectic locus. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {ρ : ℝ}

def spImage (S : Mat d) : SpGroup d := by
  classical
  exact if h : S ∈ Matrix.symplecticGroup (Fin d) ℝ then ⟨S,h⟩ else 1

theorem spImage_val {S : Mat d} (h : S ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    (spImage S).val = S := by
  simp [spImage,h]

theorem spWindow_mono {δ : ℝ} (h : δ ≤ ρ) : spWindow d δ ⊆ spWindow d ρ :=
  preimage_mono (closedBall_subset_closedBall h)

private theorem ball_product {E : Type*} [MetricSpace E] [Monoid E] [ContinuousMul E]
    (hρ : 0 < ρ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧
      ∀ S ∈ closedBall (1:E) δ, ∀ T ∈ closedBall (1:E) δ, S*T ∈ closedBall (1:E) ρ := by
  let e := ((1:E),(1:E))
  have hl : Tendsto Prod.fst (𝓝 e) (𝓝 (1:E)) := continuous_fst.tendsto e
  have hr : Tendsto Prod.snd (𝓝 e) (𝓝 (1:E)) := continuous_snd.tendsto e
  have ht : Tendsto (fun p : E × E => p.1*p.2) (𝓝 e) (𝓝 1) := by
    simpa only [one_mul] using! hl.mul hr
  obtain ⟨u,hu,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (ht.eventually (closedBall_mem_nhds 1 hρ))
  refine ⟨min ρ u,lt_min hρ hu,min_le_left _ _,?_⟩
  intro S hS T hT
  have h' : (S,T) ∈ closedBall e u := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨closedBall_subset_closedBall (min_le_right _ _) hS,
      closedBall_subset_closedBall (min_le_right _ _) hT⟩
  exact h h'

theorem spWindow_product (d : ℕ) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧
      ∀ S ∈ spWindow d δ, ∀ T ∈ spWindow d δ, S*T ∈ spWindow d ρ := by
  obtain ⟨δ,hδ,hle,h⟩ := ball_product (E := Mat d) hρ
  exact ⟨δ,hδ,hle,fun S hS T hT => h S.val hS T.val hT⟩

def comparisonG (P Q : Mat d) (z : ℝ × ℝ) := spImage (comparisonC P Q z.1 z.2)

theorem comparisonG_window (hp : P.IsSymm) (hq : Q.IsSymm) (hρ : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℝ × ℝ, |z.1| ≤ R → |z.2| ≤ R →
      comparisonG P Q z ∈ spWindow d ρ ∧
      (comparisonG P Q z).val = comparisonC P Q z.1 z.2 := by
  have ht : Tendsto (Function.uncurry (comparisonC P Q)) (𝓝 0) (𝓝 1) := by
    rw [←show Function.uncurry (comparisonC P Q) 0 = 1 from comparisonC_zero P Q]
    exact (comparisonC_smooth P Q).continuousAt
  obtain ⟨R,hR,hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((comparisonC_symplectic hp hq).and (ht.eventually (closedBall_mem_nhds 1 hρ)))
  refine ⟨R,hR,fun z hx hy => ?_⟩
  have hz : z ∈ closedBall (0:ℝ × ℝ) R := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le hx hy
  obtain ⟨hs,hb⟩ := hh hz
  refine ⟨?_,spImage_val hs⟩
  change (spImage (comparisonC P Q z.1 z.2)).val ∈ closedBall (1:Mat d) ρ
  rw [spImage_val hs]
  exact hb

#print axioms spWindow_product
#print axioms comparisonG_window
end Flandrin.Graph
