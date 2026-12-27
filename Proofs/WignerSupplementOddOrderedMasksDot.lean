module
public import WignerSupplementOddLegRescaleDot

@[expose] public section

/-! Reindex the actual finite Cartesian product of independent
dyadic profiles into its two scale-ordered triangular domains.
The diagonal occurs in the first domain only. The normalized
product measure and the physical variables are the author's
maskMeasure and maskArgs, with no extra multiplicity. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology BigOperators

def oddRectangleDot (J : ℕ) : Finset MaskIndex :=
  (Finset.range J) ×ˢ (Finset.range J)

def oddOrderedMaskDot (J : ℕ) : Finset MaskIndex :=
  (oddRectangleDot J).filter (fun p => p.1+p.2 < J)

def oddStrictOrderedMaskDot (J : ℕ) : Finset MaskIndex :=
  (oddOrderedMaskDot J).filter (fun p => 0 < p.2)

theorem mem_oddOrderedMask_dot {J : ℕ} {p : MaskIndex} :
    p ∈ oddOrderedMaskDot J ↔ p.1+p.2 < J := by
  simp only [oddOrderedMaskDot,oddRectangleDot,Finset.mem_filter,Finset.mem_product,
    Finset.mem_range]
  omega

theorem mem_oddStrictOrderedMask_dot {J : ℕ} {p : MaskIndex} :
    p ∈ oddStrictOrderedMaskDot J ↔ p.1+p.2 < J ∧ 0 < p.2 := by
  rw [oddStrictOrderedMaskDot,Finset.mem_filter,mem_oddOrderedMask_dot]

/-- Large first coordinate in the first mask; equality of the
two physical scale indices is deliberately included here. -/
theorem oddOrdered_sum_dot {E : Type*} [AddCommMonoid E]
    (J : ℕ) (f : MaskIndex → E) :
    (∑ p ∈ oddOrderedMaskDot J, f (p.1,p.1+p.2)) =
      ∑ p ∈ (oddRectangleDot J).filter (fun p => p.1 ≤ p.2), f p := by
  classical
  refine Finset.sum_bij (fun p _ => (p.1,p.1+p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_oddOrderedMask_dot.mp hp
    simp only [Finset.mem_filter,oddRectangleDot,Finset.mem_product,Finset.mem_range,
      Prod.fst,Prod.snd]
    omega
  · intro p hp q hq he
    have h₁ : p.1 = q.1 := (Prod.mk.inj he).1
    have h₂ : p.1+p.2 = q.1+q.2 := (Prod.mk.inj he).2
    exact Prod.ext h₁ (by omega)
  · intro q hq
    simp only [Finset.mem_filter,oddRectangleDot,Finset.mem_product,Finset.mem_range] at hq
    refine ⟨(q.1,q.2-q.1),mem_oddOrderedMask_dot.mpr (by omega),?_⟩
    exact Prod.ext rfl (by omega)
  · intro p hp
    rfl

/-- The reverse orientation uses strictly positive scale offset,
so the common diagonal cannot be counted twice. -/
theorem oddStrictOrdered_sum_dot {E : Type*} [AddCommMonoid E]
    (J : ℕ) (f : MaskIndex → E) :
    (∑ p ∈ oddStrictOrderedMaskDot J, f (p.1+p.2,p.1)) =
      ∑ p ∈ (oddRectangleDot J).filter (fun p => ¬p.1 ≤ p.2), f p := by
  classical
  refine Finset.sum_bij (fun p _ => (p.1+p.2,p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_oddStrictOrderedMask_dot.mp hp
    simp only [Finset.mem_filter,oddRectangleDot,Finset.mem_product,Finset.mem_range,
      Prod.fst,Prod.snd]
    omega
  · intro p hp q hq he
    have h₁ : p.1+p.2 = q.1+q.2 := congrArg Prod.fst he
    have h₂ : p.1 = q.1 := congrArg Prod.snd he
    exact Prod.ext h₂ (by omega)
  · intro q hq
    simp only [Finset.mem_filter,oddRectangleDot,Finset.mem_product,Finset.mem_range] at hq
    refine ⟨(q.2,q.1-q.2),mem_oddStrictOrderedMask_dot.mpr (by omega),?_⟩
    exact Prod.ext (by omega) rfl
  · intro p hp
    rfl

theorem oddRectangle_partition_dot {E : Type*} [AddCommMonoid E]
    (J : ℕ) (f : MaskIndex → E) :
    (∑ p ∈ oddRectangleDot J, f p) =
      (∑ p ∈ oddOrderedMaskDot J, f (p.1,p.1+p.2)) +
      (∑ p ∈ oddStrictOrderedMaskDot J, f (p.1+p.2,p.1)) := by
  rw [oddOrdered_sum_dot,oddStrictOrdered_sum_dot]
  exact (Finset.sum_filter_add_sum_filter_not (oddRectangleDot J)
    (fun p => p.1 ≤ p.2) f).symm

theorem orderedScale_eq_dot (r : ℝ) (i l : ℕ) :
    scale (scale r i) l = scale r (i+l) := by
  unfold scale
  rw [pow_add]
  ring

def orderedProfileLeftDot (ψ : ℕ → ℝ → ℂ) (p : MaskIndex) : ℝ → ℂ :=
  ψ p.1

def orderedProfileRightDot (χ : ℕ → ℝ → ℂ) (p : MaskIndex) : ℝ → ℂ :=
  χ (p.1+p.2)

theorem orderedProfileLeft_local_dot {ψ : ℕ → ℝ → ℂ} {A : ℝ}
    (hψ : ∀ i, LocalBump (ψ i) A) (p : MaskIndex) :
    LocalBump (orderedProfileLeftDot ψ p) A := hψ _

theorem orderedProfileRight_local_dot {ψ : ℕ → ℝ → ℂ} {A : ℝ}
    (hψ : ∀ i, LocalBump (ψ i) A) (p : MaskIndex) :
    LocalBump (orderedProfileRightDot ψ p) A := hψ _

/-- The author's exact finite vector-integral mask has the stated
sum of normalized scalar pairings, with the physical arguments
taken literally from maskArgs. -/
theorem literalOpposingMaskWeyl_sum_dot {d : ℕ} (ε : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (A a b r : ℝ) (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    literalOpposingMaskWeylDot ε s ψ χ a b r u v =
      ∑ p ∈ s, normalizedOddPairDot ε (ψ p) (χ p) a b
        (scale r p.1) (scale (scale r p.1) p.2) u v := by
  let g : MaskPoint s → ℝ × ℝ := maskMap s id r
  let C := ∫ z, ‖wignerPhase u v z‖ ∂phaseVolume d
  have hg : Measurable g := maskMap_measurable s measurable_id r
  have hk := maskKernel_integrable hψ hχ a b r
  have hi : Integrable (fun z : MaskPoint s =>
      maskKernel s ψ χ a b r z * undampedForm ε (g z) u v) (maskMeasure s) := by
    apply (hk.norm.mul_const C).mono'
      (hk.aestronglyMeasurable.mul
        ((undampedForm_meas ε u v).comp_measurable hg).aestronglyMeasurable)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (undampedForm_bound ε hu hv _) (norm_nonneg _)
  unfold literalOpposingMaskWeylDot maskMeasure
  erw [integral_prod _ hi,integral_count,← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro p hp
  unfold normalizedOddPairDot normalizedOddLegDot maskKernel maskWeight g maskMap maskArgs
  rw [Measure.volume_eq_prod]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp only [id_eq]; ring

/-- True rectangular coefficient sum for two independent profile
families. It is exactly the sum of the two actual ordered masks,
not merely bounded by a low-energy surrogate. -/
theorem independentOddRectangle_to_masks_dot {d : ℕ} (ε : ℝ)
    (J : ℕ) (ψ χ : ℕ → ℝ → ℂ) (A a b r : ℝ)
    (hψ : ∀ i, LocalBump (ψ i) A) (hχ : ∀ i, LocalBump (χ i) A)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    (∑ p ∈ oddRectangleDot J,
      normalizedOddPairDot ε (ψ p.1) (χ p.2) a b (scale r p.1) (scale r p.2) u v) =
      literalOpposingMaskWeylDot ε (oddOrderedMaskDot J)
        (orderedProfileLeftDot ψ) (orderedProfileRightDot χ) a b r u v +
      literalOpposingMaskWeylDot (-ε) (oddStrictOrderedMaskDot J)
        (orderedProfileLeftDot χ) (orderedProfileRightDot ψ) b a r u v := by
  rw [oddRectangle_partition_dot]
  rw [literalOpposingMaskWeyl_sum_dot ε _ _ _ A a b r
    (fun p _ => orderedProfileLeft_local_dot hψ p)
    (fun p _ => orderedProfileRight_local_dot hχ p) u v hu hv,
    literalOpposingMaskWeyl_sum_dot (-ε) _ _ _ A b a r
    (fun p _ => orderedProfileLeft_local_dot hχ p)
    (fun p _ => orderedProfileRight_local_dot hψ p) u v hu hv]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [orderedProfileLeftDot,orderedProfileRightDot,orderedScale_eq_dot]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [orderedProfileLeftDot,orderedProfileRightDot,orderedScale_eq_dot]
    exact normalizedOddPair_flip_dot ε (hψ (p.1+p.2)) (hχ p.1)
      a b (scale r (p.1+p.2)) (scale r p.1) u v hu hv

#print axioms mem_oddOrderedMask_dot
#print axioms mem_oddStrictOrderedMask_dot
#print axioms oddOrdered_sum_dot
#print axioms oddStrictOrdered_sum_dot
#print axioms oddRectangle_partition_dot
#print axioms orderedScale_eq_dot
#print axioms literalOpposingMaskWeyl_sum_dot
#print axioms independentOddRectangle_to_masks_dot
end Flandrin.InverseCutoff
