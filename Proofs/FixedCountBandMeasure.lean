module
public import FixedCountBand

@[expose] public section

/-! # Compact bands, null seams and the cut integral -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator

theorem symCut_compact (lo hi : ℝ) : IsCompact (symCut lo hi) := by
  refine (isCompact_Icc (a := -hi) (b := hi)).of_isClosed_subset ?_
    (fun _ hx => abs_le.mp hx.2)
  exact (isClosed_le continuous_const continuous_id.abs).inter
    (isClosed_le continuous_id.abs continuous_const)

variable {ι : Type*} [DecidableEq ι] {ε U : ι → ℝ}

theorem band_compact (ε U : ι → ℝ) (A Z : Finset ι) : IsCompact (band ε U A Z) := by
  apply isCompact_univ_pi
  intro i
  unfold bandAxis
  split
  · exact isCompact_Icc
  · split <;> exact symCut_compact _ _

theorem band_ne (hε : ∀ i, 0 < ε i) (A Z : Finset ι) (y : ι → ℝ)
    (hy : y ∈ band ε U A Z) (i : ι) : y i ≠ 0 := by
  have hi := mem_univ_pi.mp hy i
  unfold bandAxis at hi
  split at hi
  · exact (zero_lt_one.trans_le hi.1).ne'
  · split at hi
    · exact abs_pos.mp ((hε i).trans_le hi.1)
    · exact abs_pos.mp ((hε i).trans_le ((le_max_left _ _).trans hi.1))

variable [Fintype ι]

theorem residual_band_integrable (hε : ∀ i, 0 < ε i) (U : ι → ℝ)
    {f : (ι → ℝ) → ℂ} (hf : Continuous f) (S P A Z : Finset ι) (θ : ι → ℝ) :
    IntegrableOn (residual f A Z θ) (band ε U S P) :=
  (residual_continuousOn hf A Z θ (band_ne hε S P)).integrableOn_compact (band_compact _ _ _ _)

omit [DecidableEq ι] in
theorem seams_null : ∀ᵐ y : ι → ℝ, ∀ i, |y i| ≠ 1 := by
  have h (z : ℝ) : ∀ᵐ x : ℝ, x ≠ z := by
    rw [ae_iff]
    simp
  have hs : ∀ᵐ x : ℝ, |x| ≠ 1 := by
    filter_upwards [h 1,h (-1)] with x hx hy
    exact fun he => ((abs_eq zero_le_one).mp he).elim hx hy
  rw [ae_all_iff]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure ℝ)) i).ae hs

theorem band_no_seam {y : ι → ℝ} (hy : ∀ i, |y i| ≠ 1) (S : Finset ι) :
    y ∈ band ε U S ∅ ↔ y ∈ cut ε U ∧ S = Finset.univ.filter (fun i => |y i| < 1) := by
  constructor
  · intro h
    have h' (i : ι) := mem_univ_pi.mp h i
    constructor
    · intro i
      specialize h' i
      by_cases hi : i ∈ S
      · simp only [bandAxis,Finset.notMem_empty,ite_false,hi,ite_true] at h'
        exact ⟨h'.1,h'.2.trans (min_le_right _ _)⟩
      · simp only [bandAxis,Finset.notMem_empty,ite_false,hi] at h'
        exact ⟨(le_max_left _ _).trans h'.1,h'.2⟩
    · ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      specialize h' i
      by_cases hi : i ∈ S
      · simp only [bandAxis,Finset.notMem_empty,ite_false,hi,ite_true] at h'
        exact iff_of_true hi (lt_of_le_of_ne (h'.2.trans (min_le_left _ _)) (hy i))
      · simp only [bandAxis,Finset.notMem_empty,ite_false,hi] at h'
        exact iff_of_false hi (not_lt.mpr ((le_max_right _ _).trans h'.1))
  · rintro ⟨hx,rfl⟩
    apply mem_univ_pi.mpr
    intro i
    simp only [bandAxis,Finset.notMem_empty,ite_false,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · rename_i hi
      exact ⟨(hx i).1,le_min hi.le (hx i).2⟩
    · rename_i hi
      exact ⟨max_le (hx i).1 (le_of_not_gt hi),(hx i).2⟩

theorem integral_cut_partition (ε U : ι → ℝ) (g : (ι → ℝ) → ℂ)
    (hg : ∀ S : Finset ι, IntegrableOn g (band ε U S ∅)) :
    (∫ y in cut ε U, g y) = ∑ S : Finset ι, ∫ y in band ε U S ∅, g y := by
  have h : (cut ε U).indicator g =ᵐ[volume]
      fun y => ∑ S : Finset ι, (band ε U S ∅).indicator g y := by
    filter_upwards [seams_null] with y hy
    by_cases hx : y ∈ cut ε U
    · let S := Finset.univ.filter (fun i => |y i| < 1)
      have hs : y ∈ band ε U S ∅ := (band_no_seam hy S).mpr ⟨hx,rfl⟩
      rw [Finset.sum_eq_single_of_mem S (Finset.mem_univ _),indicator_of_mem hx,indicator_of_mem hs]
      exact fun T _ ht => indicator_of_notMem (fun hT => ht ((band_no_seam hy T).mp hT).2) _
    · rw [indicator_of_notMem hx]
      exact (Finset.sum_eq_zero fun T _ => indicator_of_notMem
        (fun hT => hx ((band_no_seam hy T).mp hT).1) _).symm
  rw [←integral_indicator (cut_compact ε U).measurableSet,integral_congr_ae h,
    integral_finsetSum _ (fun S _ => (hg S).integrable_indicator (band_compact ε U S ∅).measurableSet)]
  exact Finset.sum_congr rfl fun S _ => integral_indicator (band_compact ε U S ∅).measurableSet

#print axioms integral_cut_partition
end Flandrin.FixedCount.Difference
