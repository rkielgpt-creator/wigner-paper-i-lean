module
public import FixedCanonical
public import FixedGaussianBoolean
@[expose] public section

/-! Arbitrary Boolean sublevel sets in the original physical variables.
The complementary bits used by the scalar estimate are strict. The
identity of the sets is pointwise, even on a constant level. -/

noncomputable section
namespace Flandrin.FixedCount
open Matrix
open scoped Matrix
variable {d r n : ℕ} {ι : Type*}

def booleanCut (A : ι → Quad d) (l : ι → Phase d) (c T : ι → ℝ)
    (φ : (ι → Bool) → Prop) : Set (PhaseX d) :=
  {x | φ (fun i => decide (affineQuad (A i) (l i) (c i) (splitP d x) ≤ T i))}

def flipBits (φ : (ι → Bool) → Prop) (v : ι → Bool) : Prop :=
  φ (fun i => !(v i))

theorem canonical_pullback (A : ι → Quad (r+n)) (l : ι → Phase (r+n)) (c T : ι → ℝ)
    (φ : (ι → Bool) → Prop) (S : (Pair r × Pair n) ≃ₗ[ℝ] Phase (r+n))
    (hs : ∀ x y, S x ⬝ᵥ Jc (r+n) *ᵥ S y = pairing x.1 y.1 + pairing x.2 y.2)
    (t : Phase (r+n)) (a : ι → Vec r) (D : FlatData ι n)
    (hq : ∀ (i : ι) (x : Pair r) (q p : Vec n),
      affineQuad (A i) (l i) (c i) (t + S (x,(q,p))) =
        (∑ k, a i k * ((x.1 k)^2 + (x.2 k)^2)) +
        p ⬝ᵥ (D.B i *ᵥ p) + D.b i ⬝ᵥ p + D.v i ⬝ᵥ q + D.c i) :
    (affSymp ((splitP _).symm t) _ (canonical_matrix S hs)) ⁻¹' booleanCut A l c T φ =
      D.normalPattern (fun k i => a i k) (-T) (flipBits φ) := by
  ext x
  simp only [booleanCut,Set.mem_preimage,Set.mem_ofPred_eq,FlatData.normalPattern,flipBits]
  apply iff_of_eq
  apply congrArg φ
  funext i
  rw [canonical_apply S hs,hq,dotProduct_neg]
  have he (u : ℝ) : decide (u ≤ T i) = !(decide (0 < -T i + u)) := by
    by_cases h : u ≤ T i
    · simp [h,show ¬0 < -T i + u by linarith]
    · simp [h,show 0 < -T i + u by linarith]
  rw [he,Pi.neg_apply]
  simp only [FlatData.normalPolynomial,quadraticWindow,qCoord,pCoord]
  congr 4; ring

#print axioms canonical_pullback
end Flandrin.FixedCount
