module
public import OpposingRetainedPartition

@[expose] public section

/-! §§6.8–6.9. The whole low block reduces to the absolute exterior
bound and synthesis on the compact large-output window. The insertion
of the prescribed Q and the small-output localization are estimates
here, independent of the choice of low temporal masks. -/
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low OpposingCutoff.Small

variable {ε δ μ A s T a R M q d u v C E J : ℝ} {j : ℕ} {χ : ℝ → ℝ}

theorem retained_remainder_pair (I : Finset ℤ) (P : ℤ → Cutoff 4)
    (G Y : ℤ → PhysOp 4) (Q : ℤ → Symbol Four) (ε : ℝ)
    (he : ∑ i ∈ I, ‖G i - Y i‖ ≤ E)
    (hj : ∑ i ∈ I, ‖physicalCoordinates (Y i) -
        (freqOp (Q i)).comp (physicalCoordinates (Y i))‖ ≤ J)
    (hc : ∀ L : ℤ → Operator Four, Left L Q →
        ‖∑ i ∈ I, (synthesisOp L Q i).comp (physicalCoordinates (Y i))‖ ≤ C) :
    ‖∑ i ∈ I, G i‖ ≤ C+J+E ∧
    ‖∑ i ∈ I, (transform 4 ε (P i).position).comp (G i)‖ ≤ C+J+E := by
  rw [physicalCoordinates_sum,physicalCoordinates_sum]
  simp only [physicalCoordinates_comp]
  have he' : ∑ i ∈ I, ‖physicalCoordinates (G i) - physicalCoordinates (Y i)‖ ≤ E := by
    simpa only [← physicalCoordinates_sub,physicalCoordinates_norm] using he
  have h (L : ℤ → Operator Four) (hl : Left L Q) :
      ‖∑ i ∈ I, (L i).comp (physicalCoordinates (G i))‖ ≤ C+J+E := by
    let U := ∑ i ∈ I, (L i).comp (physicalCoordinates (G i))
    let V := ∑ i ∈ I, (L i).comp (physicalCoordinates (Y i))
    have hv : ‖V‖ ≤ C+J := (remainder_pair I hl hj hc).2
    have hu : ‖U-V‖ ≤ E := left_error I (fun i _ => hl.bound i) he'
    change ‖U‖ ≤ C+J+E
    rw [show U = V + (U-V) by abel]
    exact
      (norm_add_le V (U-V)).trans (add_le_add hv hu)
  exact ⟨by simpa only [ContinuousLinearMap.id_comp] using h _ (Left.identity Q),
    h _ (swap_left ε P Q)⟩

/-- The exterior piece consists of the two spatial complements. Its
pointwise normalized mask is exteriorMask, zero on the near-time set. -/
def exteriorBlocks (ε : ℝ) (hM : 0 < M) (j : ℕ) (χ : ℝ → ℝ)
    (m : ℤ → ℝ × ℝ → ℂ) (s a R T : ℝ) (i : ℤ) :=
  lowRemainder ε hM j χ m s a R i - retainedBlocks ε hM j χ m s T i

theorem physical_retained_reduction (w : RetainedWindows ε δ μ A a R s T d u v)
    (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      Overlap (outputShell ε M u v) (overlapFactor k) ∧
      ∀ (I : Finset ℤ) (m : ℤ → ℝ × ℝ → ℂ),
      (∀ i ∈ I, dyadic i ≤ d) → (∀ i ∈ I, 1 ≤ M*dyadic i) →
      (∀ i ∈ I, LowMask (paperB ε) (dyadic i) d (m i)) →
      let Y := retainedBlocks ε hM j χ m s T
      let Q := outputShell ε M u v
      ∀ C E : ℝ, (∑ i ∈ I, ‖exteriorBlocks ε hM j χ m s a R T i‖ ≤ E) →
      (∀ L : ℤ → Operator Four, Left L Q →
        ‖∑ i ∈ I, (synthesisOp L Q i).comp (physicalCoordinates (Y i))‖ ≤ C) →
      ‖∑ i ∈ I, lowBlocks ε hM j χ m i‖ ≤ 2*(C+E)+D := by
  obtain ⟨P,hP,hsmall⟩ := physical_shell_error w.window w.small w.large.within hε hj hχ hs
  obtain ⟨J,hJ,hlarge⟩ := retained_error_sum w.window w.large le_rfl hε hj hχ hs
  obtain ⟨k,hk⟩ := outputShell_overlap w.large.inner w.large.outer ε
  refine ⟨2*J+P*2,by positivity,k,?_⟩
  intro M hM hl
  refine ⟨hk M hM,?_⟩
  intro I m hq hL hm Y Q C E he hc
  let G := lowRemainder ε hM j χ m s a R
  have hY := hlarge M hM hl I m hq hL hm
  obtain ⟨hG,hP'⟩ := retained_remainder_pair I (inputWindow a R M) G Y Q ε he hY hc
  let H := lowBlocks ε hM j χ m
  let B := fun i => (inputWindow a R M i).position
  have herr : ∑ i ∈ I, ‖(transform 4 ε (B i)).comp
      (smallOutput (diskPosition s M) H B i)‖ ≤ P*2 := by
    apply sum_low_dyadic hL hP
    intro i hi n hn
    exact hsmall M hM hl (dyadic i) (dyadic_pos i) ((hq i hi).trans w.large.within)
      n hn (m i) (hm i hi)
  refine (ordered_bound ε I (diskPosition s M) H B
    (fun i _ => transform_block 4 ε _ M j χ (m i)) (Cutoff.position_norm _) hG hP' herr).trans_eq ?_
  ring

end Flandrin.OpposingShell
