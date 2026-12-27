module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite cell overlap and localized L² pairing summation

The L²-only localization route for the short-separation estimate in
S. I. Trapasso, arXiv:2612.40076v1, §4.2.  These are genuine finite
interval/measure facts.  The ratio premise is the exact mathematical
input from the stopping-partition Lemma 4.2; no such partition is
assumed to exist without its own proof.  No maximal Hilbert transform
or uniform convex graph bound is used.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Closed double of a nonempty half-open cell; endpoints of these
intervals do not affect their Lebesgue measure. -/
def cellDoubleDot (a b : ℝ) : Set ℝ :=
  Icc (a-(b-a)/2) (b+(b-a)/2)

/-- The literal cell is contained in its double. -/
theorem cell_subset_double_dot {a b : ℝ} (hab : a<b) :
    Ico a b ⊆ cellDoubleDot a b := by
  intro x hx
  change a-(b-a)/2 ≤ x ∧ x ≤ b+(b-a)/2
  constructor <;> linarith [hx.1,hx.2]

/-- Finite disjoint intervals with 16-comparable lengths whenever
their doubles intersect have at most 48 doubles covering any point. -/
theorem finite_cell_doubles_overlap_dot {ι : Type*} (s : Finset ι)
    (a b : ι→ℝ) (hpos : ∀ i∈s, a i < b i)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)))
    (hRatio : ∀ i∈s, ∀ j∈s, ∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i ≤ 16*(b j-a j))
    (x : ℝ) : (s.filter (fun i => x∈cellDoubleDot (a i) (b i))).card ≤ 48 := by
  classical
  let T := s.filter (fun i => x∈cellDoubleDot (a i) (b i))
  change T.card ≤ 48
  by_cases ht : T.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T (fun i => b i-a i) ht
    have hTs : ∀ i∈T, i∈s := fun i hi => (Finset.mem_filter.mp hi).1
    have hTx : ∀ i∈T, x∈cellDoubleDot (a i) (b i) :=
      fun i hi => (Finset.mem_filter.mp hi).2
    let d := b j-a j
    have hd : 0<d := sub_pos.mpr (hpos j (hTs j hj))
    have hlen : ∀ i∈T, b i-a i ≤ 16*d :=
      fun i hi => hRatio i (hTs i hi) j (hTs j hj) x (hTx i hi) (hTx j hj)
    have hcover : (⋃ i∈T, Ico (a i) (b i)) ⊆ Icc (x-24*d) (x+24*d) := by
      intro y hy
      obtain ⟨i,hy⟩ := mem_iUnion.mp hy
      obtain ⟨hi,hy⟩ := mem_iUnion.mp hy
      have hxi := hTx i hi
      change a i-(b i-a i)/2 ≤ x ∧ x ≤ b i+(b i-a i)/2 at hxi
      exact ⟨by linarith [hxi.2,hy.1,hlen i hi],
        by linarith [hxi.1,hy.2,hlen i hi]⟩
    have hsubdis : (↑T : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)) := by
      intro i hi k hk hne
      exact hdis (hTs i hi) (hTs k hk) hne
    have hμ : (volume : Measure ℝ).real (⋃ i∈T, Ico (a i) (b i)) =
        ∑ i∈T, (b i-a i) := by
      rw [measureReal_biUnion_finset hsubdis (fun _ _ => measurableSet_Ico)
        (fun i hi => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Real.volume_real_Ico_of_le (hpos i (hTs i hi)).le
    have hcap := measureReal_mono (μ:=(volume : Measure ℝ)) hcover
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [hμ,Real.volume_real_Icc_of_le (by linarith : x-24*d ≤ x+24*d)] at hcap
    have hlow : (T.card:ℝ)*d ≤ ∑ i∈T, (b i-a i) := by
      calc
        _ = ∑ i∈T,d := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i hi => hmin i hi
    have hcard : (T.card:ℝ) ≤ 48 := by
      apply (le_of_mul_le_mul_right ?_ hd)
      linarith
    exact_mod_cast hcard
  · have hEmpty : T=∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [hEmpty]

/-- Disjoint output cells have pointwise multiplicity at most one. -/
theorem finite_disjoint_overlap_one_dot {ι α : Type*} (s : Finset ι)
    (U : ι→Set α) (hd : (↑s : Set ι).PairwiseDisjoint U) (x : α) :
    (s.filter (fun i => x∈U i)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  exact (Set.disjoint_left.mp (hd hi'.1 hj'.1 hne)) hi'.2 hj'.2

/-- Exact pointwise counting-to-energy inequality; it does not require
that the sets be intervals. -/
theorem finite_overlap_energy_dot {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (U : ι→Set α) (M : ℕ)
    (hmeas : ∀ i∈s, MeasurableSet (U i))
    (hOverlap : ∀ x, (s.filter (fun i => x∈U i)).card ≤ M)
    (e : α→ℝ) (he : Integrable e μ) (he0 : ∀ x, 0≤e x) :
    ∑ i∈s, (∫ x in U i, e x ∂μ) ≤ (M:ℝ)*(∫ x, e x ∂μ) := by
  classical
  have hI : ∀ i∈s, Integrable ((U i).indicator e) μ :=
    fun i hi => he.indicator (hmeas i hi)
  have hpoint (x : α) : ∑ i∈s, (U i).indicator e x ≤ (M:ℝ)*e x := by
    have hEq : ∑ i∈s, (U i).indicator e x =
        ∑ i∈s.filter (fun i => x∈U i), e x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Set.indicator_apply]
    rw [hEq,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap x) (he0 x)
  calc
    _ = ∑ i∈s, (∫ x, (U i).indicator e x ∂μ) :=
      Finset.sum_congr rfl fun i hi => (integral_indicator (hmeas i hi)).symm
    _ = ∫ x, ∑ i∈s, (U i).indicator e x ∂μ :=
      (integral_finsetSum s hI).symm
    _ ≤ ∫ x, (M:ℝ)*e x ∂μ :=
      integral_mono (integrable_finsetSum s hI) (he.const_mul _) hpoint
    _ = _ := integral_const_mul _ _

/-- A finite sum of localized complex pairings with separate input-
and output-overlap multiplicities. This one theorem handles both the
short-band main term (one disjoint side) and the short-kernel
error terms (two bounded-overlap sides). The actual block estimates
are premises to this summation lemma, not inferred from overlap. -/
theorem finite_localized_pairing_sum_dot {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (U V : ι→Set α) (M N : ℕ)
    (hU : ∀ i∈s, MeasurableSet (U i)) (hV : ∀ i∈s, MeasurableSet (V i))
    (hMU : ∀ x, (s.filter (fun i => x∈U i)).card ≤ M)
    (hNV : ∀ x, (s.filter (fun i => x∈V i)).card ≤ N)
    (e g : α→ℝ) (he : Integrable e μ) (hg : Integrable g μ)
    (he0 : ∀ x, 0≤e x) (hg0 : ∀ x, 0≤g x)
    (K : ℝ) (hK : 0≤K) (z : ι→ℂ)
    (hLocal : ∀ i∈s, ‖z i‖ ≤ K*
      (Real.sqrt (∫ x in U i,e x ∂μ)*Real.sqrt (∫ x in V i,g x ∂μ))) :
    ‖∑ i∈s,z i‖ ≤ K*
      (Real.sqrt ((M:ℝ)*(∫ x,e x ∂μ))*
        Real.sqrt ((N:ℝ)*(∫ x,g x ∂μ))) := by
  let E (i : ι) := ∫ x in U i,e x ∂μ
  let G (i : ι) := ∫ x in V i,g x ∂μ
  have hE : ∀ i, 0≤E i := fun i => integral_nonneg he0
  have hG : ∀ i, 0≤G i := fun i => integral_nonneg hg0
  have hSumE : ∑ i∈s,E i ≤ (M:ℝ)*(∫ x,e x ∂μ) :=
    finite_overlap_energy_dot μ s U M hU hMU e he he0
  have hSumG : ∑ i∈s,G i ≤ (N:ℝ)*(∫ x,g x ∂μ) :=
    finite_overlap_energy_dot μ s V N hV hNV g hg hg0
  calc
    _ ≤ ∑ i∈s, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ i∈s, K*(Real.sqrt (E i)*Real.sqrt (G i)) :=
      Finset.sum_le_sum hLocal
    _ = K*(∑ i∈s,Real.sqrt (E i)*Real.sqrt (G i)) :=
      (Finset.mul_sum ..).symm
    _ ≤ K*(Real.sqrt (∑ i∈s,E i)*Real.sqrt (∑ i∈s,G i)) :=
      mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le s hE hG) hK
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hSumE) (Real.sqrt_le_sqrt hSumG)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hK

#print axioms cell_subset_double_dot
#print axioms finite_cell_doubles_overlap_dot
#print axioms finite_disjoint_overlap_one_dot
#print axioms finite_overlap_energy_dot
#print axioms finite_localized_pairing_sum_dot
end Wigner.PaperOneTrapasso
