module
public import PaperOneTrapassoSchurPair
public import PaperOneTrapassoShortKernelGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The actual localized near-kernel error for the finite stopping cells

Trapasso arXiv:2612.40076v1 §4.2, L²-only localization. The input
from the actual stopping geometry is still explicit: disjoint cells,
comparable intersecting doubles, midpoint membership and curvature
phase error. No abstract per-block operator estimate is assumed.
The uniform block constant 600 is proved from the pointwise
physical short-kernel error and the doubled cell measure. The
finite overlap summation therefore controls the actual error.
The main fixed-cut Hilbert term and global geometry are separate.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped ComplexConjugate BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- The actual double has Lebesgue length 2s. -/
theorem cellDouble_real_length_dot {a b : ℝ} (hab : a<b) :
    (volume : Measure ℝ).real (cellDoubleDot a b)=2*(b-a) := by
  unfold cellDoubleDot
  rw [Real.volume_real_Icc_of_le (by linarith : a-(b-a)/2≤b+(b-a)/2)]
  ring

/-- Kernel supported on the literal doubled cell and bounded there
by 300/s. The exact global pairing is integrable, and the finite
measure Schur estimate gives 600 times the two localized L² norms. -/
theorem actual_short_error_block_bound_dot {a b : ℝ} (hab : a<b)
    (K : ℝ×ℝ→ℂ) (u v : ℝ→ℂ)
    (hK : Measurable K) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun y => ‖u y‖^2)) (hvI : Integrable (fun x => ‖v x‖^2))
    (hCap : ∀ z, ‖K z‖ ≤
      if z.1∈cellDoubleDot a b ∧ z.2∈cellDoubleDot a b then 300/(b-a) else 0) :
    Integrable (fun z => conj (v z.1)*K z*u z.2) ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume K u v‖ ≤
      600*(Real.sqrt (∫ x in cellDoubleDot a b,‖v x‖^2)*
        Real.sqrt (∫ y in cellDoubleDot a b,‖u y‖^2)) := by
  let D := cellDoubleDot a b
  let μ : Measure ℝ := volume.restrict D
  let F : ℝ×ℝ→ℂ := fun z => conj (v z.1)*K z*u z.2
  have hs : 0<b-a := sub_pos.mpr hab
  have hDfin : (volume : Measure ℝ) D ≠ ∞ := by
    unfold D cellDoubleDot
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hDfin
  have hOff (z : ℝ×ℝ) (hz : z∉D×ˢD) : F z=0 := by
    have hz' : ¬ (z.1∈D ∧ z.2∈D) := hz
    have h := hCap z
    change ‖K z‖ ≤ (if z.1∈D ∧ z.2∈D then 300/(b-a) else 0) at h
    rw [ite_eq_right hz'] at h
    have hKz : K z=0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp [F,hKz]
  have hBound (z : ℝ×ℝ) : ‖K z‖≤300/(b-a) := by
    have h := hCap z
    split_ifs at h with hz
    · exact h
    · exact h.trans (by positivity)
  have hLocal := bounded_finite_kernel_pair_dot μ μ K u v hK hu hv
    huI.restrict hvI.restrict (M:=300/(b-a)) (by positivity) hBound
  have hLocI : IntegrableOn F (D×ˢD) ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn,← Measure.prod_restrict]
    exact hLocal.1
  have hFullI : Integrable F ((volume : Measure ℝ).prod volume) :=
    hLocI.integrable_of_forall_notMem_eq_zero hOff
  have hPair : schurPairDot volume volume K u v = schurPairDot μ μ K u v := by
    change (∫ z,F z ∂(volume : Measure ℝ).prod volume)=∫ z,F z ∂μ.prod μ
    rw [show μ.prod μ=((volume : Measure ℝ).prod volume).restrict (D×ˢD) by
      exact Measure.prod_restrict D D]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hOff).symm
  have hMass : μ.real univ*(300/(b-a))=600 := by
    unfold μ
    rw [measureReal_restrict_apply_univ,cellDouble_real_length_dot hab]
    calc
      _ = 2*((300/(b-a))*(b-a)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs.ne']; norm_num
  refine ⟨hFullI,?_⟩
  rw [hPair]
  refine hLocal.2.trans_eq ?_
  simp only [hMass,Real.sqrt_mul (by norm_num : (0:ℝ)≤600)]
  change Real.sqrt 600*Real.sqrt (∫ x in D,‖v x‖^2)*
      (Real.sqrt 600*Real.sqrt (∫ y in D,‖u y‖^2)) =
      600*(Real.sqrt (∫ x in D,‖v x‖^2)*Real.sqrt (∫ y in D,‖u y‖^2))
  rw [show Real.sqrt 600*Real.sqrt (∫ x in D,‖v x‖^2)*
        (Real.sqrt 600*Real.sqrt (∫ y in D,‖u y‖^2)) =
      (Real.sqrt 600)^2*(Real.sqrt (∫ x in D,‖v x‖^2)*
        Real.sqrt (∫ y in D,‖u y‖^2)) by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ)≤600)]

/-- The exact physical near-cut difference on a finite output/midpoint
window. The output cells select s(x); the midpoint cells select
s((x+y)/2). They need not have the same lengths. -/
def shortCellErrorValueDot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    (j : ι) (ε : ℝ) (δ : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℂ :=
  if (z.1+z.2)/2∈Ico (a j) (b j) then
    ∑ i∈s, if z.1∈Ico (a i) (b i) then
      ((if ε < |z.1-z.2| ∧ |z.1-z.2|<b j-a j then
          shortGaugedValueDot (δ z) (z.1-z.2) else 0)-
       (if ε < |z.1-z.2| ∧ |z.1-z.2|<(b i-a i)/32 then
          shortPlainValueDot (z.1-z.2) else 0))
      else 0
  else 0

/-- The actual finite cutoff sum is measurable for a measurable
physical phase. Division is the total complex division function; the
singular diagonal is excluded by the separation predicate. -/
theorem shortCellErrorValue_measurable_dot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    (j : ι) (ε : ℝ) (δ : ℝ×ℝ→ℝ) (hδ : Measurable δ) :
    Measurable (shortCellErrorValueDot s a b j ε δ) := by
  have hm : Measurable (fun z : ℝ×ℝ => (z.1+z.2)/2) := by fun_prop
  have ht : Measurable (fun z : ℝ×ℝ => |z.1-z.2|) :=
    (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable.comp
      (measurable_fst.sub measurable_snd)
  have hg : Measurable (fun z : ℝ×ℝ => shortGaugedValueDot (δ z) (z.1-z.2)) := by
    unfold shortGaugedValueDot
    fun_prop
  have hp : Measurable (fun z : ℝ×ℝ => shortPlainValueDot (z.1-z.2)) := by
    unfold shortPlainValueDot
    fun_prop
  unfold shortCellErrorValueDot
  apply Measurable.ite (measurableSet_Ico.preimage hm) _ measurable_const
  refine Finset.measurable_sum s fun i _ => ?_
  apply Measurable.ite (measurableSet_Ico.preimage measurable_fst) _ measurable_const
  exact (Measurable.ite ((measurableSet_lt measurable_const ht).inter
    (measurableSet_lt ht measurable_const)) hg measurable_const).sub
    (Measurable.ite ((measurableSet_lt measurable_const ht).inter
      (measurableSet_lt ht measurable_const)) hp measurable_const)

/-- Actual pointwise bound for the finite-cell kernel above, without
replacing variable truncations by a fixed truncation. The finite
sum has at most one nonzero output-cell summand, by actual
disjointness. The phase bound is the still explicit curvature
obligation for the true supplied phase δ, not a new estimate assumed
on an unrelated kernel. -/
theorem shortCellErrorValue_cap_dot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    {j : ι} (hj : j∈s) {ε : ℝ} (hε : 0<ε) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈s,a i<b i)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)))
    (hRatio : ∀ i∈s, ∀ k∈s, ∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a k) (b k) → b i-a i≤16*(b k-a k))
    (hδ : ∀ z : ℝ×ℝ, (z.1+z.2)/2∈Ico (a j) (b j) →
      |z.1-z.2|<b j-a j → |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2))
    (z : ℝ×ℝ) :
    ‖shortCellErrorValueDot s a b j ε δ z‖ ≤
      if z.1∈cellDoubleDot (a j) (b j) ∧ z.2∈cellDoubleDot (a j) (b j)
        then 300/(b j-a j) else 0 := by
  classical
  have hs : 0<b j-a j := sub_pos.mpr (hpos j hj)
  unfold shortCellErrorValueDot
  by_cases hm : (z.1+z.2)/2∈Ico (a j) (b j)
  · rw [ite_eq_left hm]
    by_cases hx : ∃ i∈s,z.1∈Ico (a i) (b i)
    · obtain ⟨i,hi,hix⟩ := hx
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hix]
        exact short_pointwise_error_dot (hpos i hi) (hpos j hj) hε hix hm
          (hRatio i hi j hj) (hRatio j hj i hi) (hδ z hm)
      · intro k hk hne
        have hn : z.1∉Ico (a k) (b k) :=
          fun h => (Set.disjoint_left.mp (hdis hk hi hne)) h hix
        exact ite_eq_right hn
      · exact fun h => (h hi).elim
    · have hz : ∀ i∈s,z.1∉Ico (a i) (b i) := fun i hi h => hx ⟨i,hi,h⟩
      rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (hz i hi)),norm_zero]
      split_ifs <;> positivity
  · rw [ite_eq_right hm,norm_zero]
    split_ifs <;> positivity

/-- Actual finite error bound. Both overlap factors are the proved
48 for disjoint comparable doubles, not arbitrary hypotheses on
unrelated operator norms. Measurability of the actual finite sum
and the curvature phase remainder per cell are explicit. -/
theorem short_finite_error_pair_bound_dot {ι : Type*} (s : Finset ι) (a b : ι→ℝ)
    {ε : ℝ} (hε : 0<ε) (δ : ℝ×ℝ→ℝ)
    (hpos : ∀ i∈s,a i<b i)
    (hdis : (↑s : Set ι).PairwiseDisjoint (fun i => Ico (a i) (b i)))
    (hRatio : ∀ i∈s, ∀ k∈s, ∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a k) (b k) → b i-a i≤16*(b k-a k))
    (hδ : ∀ j∈s, ∀ z : ℝ×ℝ, (z.1+z.2)/2∈Ico (a j) (b j) →
      |z.1-z.2|<b j-a j → |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2))
    (hMeas : Measurable δ)
    (u v : ℝ→ℂ) (hu : Measurable u) (hv : Measurable v)
    (huI : Integrable (fun y => ‖u y‖^2)) (hvI : Integrable (fun x => ‖v x‖^2)) :
    ‖∑ j∈s,schurPairDot volume volume (shortCellErrorValueDot s a b j ε δ) u v‖ ≤
      600*(Real.sqrt ((48:ℝ)*(∫ x,‖v x‖^2))*
        Real.sqrt ((48:ℝ)*(∫ y,‖u y‖^2))) := by
  let D : ι→Set ℝ := fun i => cellDoubleDot (a i) (b i)
  have hD (i : ι) (_hi : i∈s) : MeasurableSet (D i) := measurableSet_Icc
  have hO (x : ℝ) : (s.filter (fun i => x∈D i)).card≤48 :=
    finite_cell_doubles_overlap_dot s a b hpos hdis hRatio x
  have hLocal (j : ι) (hj : j∈s) :
      ‖schurPairDot volume volume (shortCellErrorValueDot s a b j ε δ) u v‖ ≤
        600*(Real.sqrt (∫ x in D j,‖v x‖^2)*Real.sqrt (∫ y in D j,‖u y‖^2)) :=
    (actual_short_error_block_bound_dot (hpos j hj) _ u v
      (shortCellErrorValue_measurable_dot s a b j ε δ hMeas) hu hv huI hvI
      (shortCellErrorValue_cap_dot s a b hj hε δ hpos hdis hRatio (hδ j hj))).2
  exact finite_localized_pairing_sum_dot volume s D D 48 48 hD hD hO hO
    (fun x => ‖v x‖^2) (fun y => ‖u y‖^2) hvI huI
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) 600 (by norm_num)
    (fun j => schurPairDot volume volume (shortCellErrorValueDot s a b j ε δ) u v) hLocal

#print axioms cellDouble_real_length_dot
#print axioms actual_short_error_block_bound_dot
#print axioms shortCellErrorValue_measurable_dot
#print axioms shortCellErrorValue_cap_dot
#print axioms short_finite_error_pair_bound_dot
end Wigner.PaperOneTrapasso
