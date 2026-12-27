module
public import SupplementGraphStreetProjection

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

def modeMatrix (e : ℝ) := Function.uncurry (scaleSurface (symmetric e) (2*π))

theorem modeMatrix_control (e : ℝ) :
    RadialControl (scaleSurface (symmetric e) (2*π)) :=
  (symmetric_control e).scale (by positivity)

theorem modeMatrix_cont (e : ℝ) : Continuous (modeMatrix e) :=
  continuous_iff_continuousAt.mpr fun p => ((modeMatrix_control e).analytic p).continuousAt

theorem projection_windows (e : ℝ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (q : M → SpGroup 1) (δ : ℝ), Continuous q ∧ 0 < δ ∧ δ ≤ ρ ∧
      ∀ A ∈ closedBall (1:M) δ, ∀ z ∈ closedBall (0:ℝ × ℝ) δ,
      A * modeMatrix e z ∈ closedBall (1:M) ρ ∧ q (modeMatrix e z) = modeSurface e z ∧
      q (A * modeMatrix e z) = q A * q (modeMatrix e z) := by
  obtain ⟨q,hq,he⟩ := normalized_projection
  let p := ((1:M),(0:ℝ × ℝ))
  have hh : Tendsto Prod.fst (𝓝 p) (𝓝 (1:M)) := continuous_fst.tendsto p
  have hg : Tendsto (fun z : M × (ℝ × ℝ) => modeMatrix e z.2) (𝓝 p) (𝓝 1) := by
    rw [← show modeMatrix e p.2 = 1 from (modeMatrix_control e).identity]
    exact ((modeMatrix_cont e).comp continuous_snd).tendsto p
  have ht := hh.mul hg
  rw [Matrix.one_mul] at ht
  obtain ⟨u,hu,hh'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hh.eventually he).and ((hg.eventually he).and
      ((ht.eventually he).and (ht.eventually (closedBall_mem_nhds _ hr)))))
  refine ⟨q,min u ρ,hq,lt_min hu hr,min_le_right _ _,?_⟩
  intro A hA z hz
  have h : (A,z) ∈ closedBall p u := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨closedBall_subset_closedBall (min_le_left _ _) hA,
      closedBall_subset_closedBall (min_le_left _ _) hz⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh' h
  have hz' : (modeMatrix e z).det = 1 := (modeMatrix_control e).det _ _
  refine ⟨h₄,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [h₂,normalizeRows_one hz',modeSurface_val]
    rfl
  · change (q (A*modeMatrix e z)).val = (q A).val * (q (modeMatrix e z)).val
    rw [h₃,h₁,h₂,normalizeRows_mul _ hz',normalizeRows_one hz',modeRepeat_mul]

#print axioms projection_windows
end MatrixStreet
end Flandrin.Graph
