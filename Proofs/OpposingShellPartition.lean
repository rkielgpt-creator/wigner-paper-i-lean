module
public import OpposingShellSchurAnalysis
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
open Filter Topology
open Function
variable {S : ℤ → Set X}

/-- Pairwise disjoint measurable pieces covering the space up to null sets. -/
structure Partition (μ : Measure X) (S : ℤ → Set X) : Prop where
  measurable : ∀ i, MeasurableSet (S i)
  disjoint : Pairwise (Disjoint on S)
  cover : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i

namespace Partition

variable (h : Partition μ S)

def symbol (i : ℤ) : Symbol X where
  value := (S i).indicator (fun _ => 1)
  measurable := measurable_const.indicator (h.measurable i)
  bound x := by
    by_cases hx : x ∈ S i
    · simp only [Set.indicator_of_mem hx,norm_one,le_refl]
    · simp only [Set.indicator_of_notMem hx,norm_zero,zero_le_one]

def piece (i : ℤ) : Space μ →L[ℂ] Space μ := (h.symbol i).position μ

theorem piece_spec (i : ℤ) (f : Space μ) :
    ∀ᵐ x ∂μ, (h.piece i f) x = (S i).indicator (fun y => f y) x := by
  change ∀ᵐ x ∂μ, ((h.symbol i).action f) x = _
  filter_upwards [(h.symbol i).ae_action f] with x hx
  rw [hx]
  by_cases hy : x ∈ S i
  · simp only [symbol,Set.indicator_of_mem hy,one_mul]
  · simp only [symbol,Set.indicator_of_notMem hy,zero_mul]

theorem piece_sq (i : ℤ) (f : Space μ) :
    ‖h.piece i f‖^2 = ∫ x in S i, ‖f x‖^2 ∂μ := by
  rw [space_sq,← integral_indicator (h.measurable i)]
  apply integral_congr_ae
  filter_upwards [h.piece_spec i f] with x hx
  rw [hx]
  by_cases hy : x ∈ S i
  · simp only [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

theorem square_sum (f : Space μ) : HasSum (fun i => ‖h.piece i f‖^2) (‖f‖^2) := by
  have hs := hasSum_integral_iUnion h.measurable h.disjoint
    ((space_integrable f).integrableOn (s:=⋃ i, S i))
  have he : (∫ x in ⋃ i, S i, ‖f x‖^2 ∂μ) = ∫ x, ‖f x‖^2 ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [h.cover] with x hx hn
    exact False.elim (hn hx)
  rw [he,← space_sq] at hs
  simp_rw [h.piece_sq]
  exact hs

theorem bessel : Bessel h.piece 1 := by
  refine ⟨zero_le_one,?_⟩
  intro s f
  rw [one_mul,← (h.square_sum f).tsum_eq]
  exact (h.square_sum f).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)

include h in
theorem pointwise (s : Finset ℤ) (x : X) (f : X → ℂ) :
    ‖(∑ i ∈ s, (S i).indicator f x) - f x‖^2 +
      ∑ i ∈ s, ‖(S i).indicator f x‖^2 = ‖f x‖^2 := by
  by_cases he : ∃ i ∈ s, x ∈ S i
  · obtain ⟨i,hi,hx⟩ := he
    have hz (j : ℤ) (_ : j ∈ s) (hne : j ≠ i) : (S j).indicator f x = 0 :=
      Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (h.disjoint hne) hj hx) _
    rw [sum_eq_single_of_mem i hi hz,
      sum_eq_single_of_mem i hi (fun j hj hn => by rw [hz j hj hn]; simp),
      Set.indicator_of_mem hx]
    simp
  · have hz (i : ℤ) (hi : i ∈ s) : (S i).indicator f x = 0 :=
      Set.indicator_of_notMem (fun hx => he ⟨i,hi,hx⟩) _
    rw [sum_eq_zero hz,sum_eq_zero (fun i hi => by rw [hz i hi]; simp)]
    simp

end Partition

end Flandrin.OpposingShell
