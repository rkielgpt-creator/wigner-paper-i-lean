module
public import OpposingShellEnlargement
public import OpposingShellLeft

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

open FourierTransform SchwartzMap
open scoped ContDiff

variable [Nontrivial X]
variable {P Q F : ℤ → Symbol X} {φ : 𝓢(X,ℂ)} {a b C D J : ℝ}
variable {A B G : ℤ → Operator X}

def transferCost (φ : 𝓢(X,ℂ)) (M a b C D J : ℝ) (N w : ℕ) :=
  D*C*overlapFactor w + D*J*(loss X b * rate (kernelSize φ N) a M N * cost)

theorem Band.transfer (h : Band P M a b) (hM : 0 < M)
    (hd : Module.finrank ℝ X = 4) (hF : Scaled F M φ)
    (hw : (2*b)^2 ≤ (a/2)^2 * 2^w) (hQ : Overlap Q D) (hB : Left B Q)
    (s : Finset ℤ) (hA : ∀ q ∈ s, (A q).comp (posOp (P q)) = A q)
    (hC : 0 ≤ C) (hc : ∀ q ∈ s, ‖(A q).comp (complement (freqOp (F q)))‖ ≤ C)
    (hJ : 0 ≤ J) (hj : ∀ q ∈ s, ‖A q‖ ≤ J) (N : ℕ) :
    ‖∑ q ∈ s, (synthesisOp B Q q).comp ((A q).comp (complement (freqOp (F q))))‖ ≤
      transferCost φ M a b C D J N w :=
  restored_error s (hB.bessel hQ) (enlarged_analysis hM h.lower hw)
    (hF.escape_estimate h.enlarged hM hd N) hA (fun q _ => h.enlarged.absorb hM q)
    hC hc hJ hj

theorem Band.transfer_pair (h : Band P M a b) (hM : 0 < M)
    (hd : Module.finrank ℝ X = 4) (hF : Scaled F M φ)
    (hw : (2*b)^2 ≤ (a/2)^2 * 2^w) (hQ : Overlap Q D) (hB : Left B Q)
    (s : Finset ℤ) (hA : ∀ q ∈ s, (A q).comp (posOp (P q)) = A q)
    (hC : 0 ≤ C) (hc : ∀ q ∈ s, ‖(A q).comp (complement (freqOp (F q)))‖ ≤ C)
    (hJ : 0 ≤ J) (hj : ∀ q ∈ s, ‖A q‖ ≤ J) (N : ℕ) {ε : ℝ}
    (he : ∑ q ∈ s, ‖G q - (freqOp (Q q)).comp (G q)‖ ≤ ε)
    (hg : ∀ q ∈ s, G q = (A q).comp (complement (freqOp (F q)))) :
    ‖∑ q ∈ s, G q‖ ≤ transferCost φ M a b C D J N w + ε ∧
    ‖∑ q ∈ s, (B q).comp (G q)‖ ≤ transferCost φ M a b C D J N w + ε := by
  refine remainder_pair s hB he ?_
  intro L hL
  have ht := h.transfer hM hd hF hw hQ hL s hA hC hc hJ hj N
  have hh : (∑ q ∈ s, (synthesisOp L Q q).comp (G q)) =
      ∑ q ∈ s, (synthesisOp L Q q).comp ((A q).comp (complement (freqOp (F q)))) := by
    refine sum_congr rfl ?_
    intro q hq
    rw [hg q hq]
  rw [hh]
  exact ht

end Flandrin.OpposingShell
