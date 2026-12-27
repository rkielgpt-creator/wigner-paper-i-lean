module
public import SupplementGraphLineAnalytic

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

theorem line_projection_windows (d : ℕ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (q : M → SpGroup d) (δ : ℝ), Continuous q ∧ 0 < δ ∧ δ ≤ ρ ∧
      ∀ A ∈ closedBall (1:M) δ, ∀ B ∈ closedBall (1:M) δ, B.det = 1 →
      A * B ∈ closedBall (1:M) ρ ∧ q B = spImage (modeRepeat d B) ∧
      q (A * B) = q A * q B := by
  obtain ⟨q,hq,he⟩ := normalized_projection
  let p := ((1:M),(1:M))
  have hh : Tendsto Prod.fst (𝓝 p) (𝓝 (1:M)) := continuous_fst.tendsto p
  have hg : Tendsto Prod.snd (𝓝 p) (𝓝 (1:M)) := continuous_snd.tendsto p
  have ht := hh.mul hg
  rw [Matrix.one_mul] at ht
  obtain ⟨u,hu,hh'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hh.eventually he).and ((hg.eventually he).and
      ((ht.eventually he).and (ht.eventually (closedBall_mem_nhds _ hr)))))
  refine ⟨diagonalMode d ∘ q,min u ρ,(diagonalMode_cont d).comp hq,
    lt_min hu hr,min_le_right _ _,?_⟩
  intro A hA B hB hb
  have h : (A,B) ∈ closedBall p u := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨closedBall_subset_closedBall (min_le_left _ _) hA,
      closedBall_subset_closedBall (min_le_left _ _) hB⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh' h
  refine ⟨h₄,Subtype.ext ?_,?_⟩
  · change modeRepeat d (singleMode (q B).val) = _
    rw [h₂,normalizeRows_one hb,singleMode_repeat,spImage_val (modeRepeat_sympl d hb)]
  · simp only [Function.comp_apply,←diagonalMode_mul]
    congr 1
    apply Subtype.ext
    change (q (A*B)).val = (q A).val * (q B).val
    rw [h₃,h₁,h₂,normalizeRows_mul _ hb,normalizeRows_one hb,modeRepeat_mul]

theorem modeLift_small (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ, 0 < v ∧ ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ y : ℝ, |y| ≤ v →
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det ∧
      modeLift e u y ∈ closedBall (1:M) δ := by
  let V := {U : Mat 1 | singleMode U ∈ closedBall (1:M) δ}
  have hV : V ∈ 𝓝 1 := by
    have hi : singleMode 1 = 1 := by rw [←modeRepeat_one 1,singleMode_repeat]
    have h := (singleMode_analytic 1).continuousAt.tendsto
    rw [hi] at h
    exact h (closedBall_mem_nhds _ hδ)
  obtain ⟨v,hv,ht⟩ := strip_window (shearAxis_positive 1 e) (shearAxis 1 (-e)) hV
  exact ⟨v,hv,fun u hu y hy => ⟨(ht u hu y hy).1,(ht u hu y hy).2.2⟩⟩

#print axioms line_projection_windows
#print axioms modeLift_small
end MatrixStreet
end Flandrin.Graph
