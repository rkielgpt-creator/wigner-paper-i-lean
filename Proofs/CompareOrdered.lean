module
public import CompareBoxes

@[expose] public section

/-! Reindex a physical frequency mask by the larger scale and the
gap between exponents. Swapping axes is exact at the vector level. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator Real
variable {d : ℕ} {P Q : Mat d} {R r : ℝ} {s : Finset MaskIndex}

def profileVector (P Q : Mat d) (s : Finset MaskIndex) (R r : ℝ) (n : ℕ)
    (a b : ℝ) (v : PhysicalH d) :=
  separatedPhysicalVectorIntegralDot (localPhysical P Q) s r
    (separatedAuthorBumpDot (normalizedOdd R r n) a r)
    (separatedAuthorBumpDot (normalizedOdd R r n) b r) v

def gapIndex (p : MaskIndex) : MaskIndex := (p.1,p.2-p.1)

theorem profileVector_ordered (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ 1)
    {u : ℝ} (hu : 2*r ≤ u) (hs : ∀ p ∈ s, p.1 ≤ p.2) (n : ℕ) (a b : ℝ)
    (v : PhysicalH d)
    (hc : ContinuousOn (fun p => localPhysical P Q p v) (separatedLocalSquareDot u)) :
    profileVector P Q s R r n a b v =
      ∑ p ∈ s.image gapIndex, bandPiece (physicalPair P Q) v
        (largerProfile R r n) (smallerProfile R r n) a b r p := by
  have hi : InjOn gapIndex (↑s : Set MaskIndex) := by
    rintro ⟨j,k⟩ hj ⟨l,m⟩ hl he
    have hjk : j ≤ k := hs _ hj
    have hlm : l ≤ m := hs _ hl
    simp only [gapIndex,Prod.mk.injEq] at he
    exact Prod.ext he.1 (show k = m by omega)
  obtain ⟨A,_,ha⟩ := normalizedOdd_local
  rw [Finset.sum_image hi]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ h
  have h' : j ≤ k := hs _ h
  have he : scale (scale r j) (k-j) = scale r k := by
    rw [scale,scale,mul_assoc,← pow_add,Nat.add_sub_of_le h']
    rfl
  simp only [bandPiece,largerProfile,smallerProfile,gapIndex,Nat.add_sub_of_le h',he]
  exact localPhysical_box (ha R r hR hr hr' n j) (ha R r hR hr hr' n k)
    hr hu a b v hc

theorem profileVector_swap (P Q : Mat d) (s : Finset MaskIndex) (R r : ℝ) (n : ℕ)
    (a b : ℝ) (v : PhysicalH d) :
    profileVector P Q s R r n a b v =
      profileVector Q P (s.image Prod.swap) R r n b a v := by
  let : SFinite separatedBumpMeasureDot := by unfold separatedBumpMeasureDot; infer_instance
  unfold profileVector separatedPhysicalVectorIntegralDot
  rw [Finset.sum_image Prod.swap_injective.injOn]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ _
  simp only [Prod.swap_prod_mk,separatedScaledBoxDot,separatedWeightedBoxDot]
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  dsimp only [Prod.snd_swap,Prod.fst_swap,localPhysical,physicalPair,mix]
  rw [mul_comm,add_comm]

#print axioms profileVector_ordered
#print axioms profileVector_swap
end Flandrin.Graph
