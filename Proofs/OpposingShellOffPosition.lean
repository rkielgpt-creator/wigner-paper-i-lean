module
public import OpposingShellKernel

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

variable {a b C : ℝ} {N : ℕ} {P P' F : ℤ → Symbol X}
variable {K : ℤ → X → ℂ} {T : ℤ → Operator X}

def loss (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (b : ℝ) := 8*b^2*mass X^2

theorem loss_nonneg : 0 ≤ loss X b := by unfold loss; positivity

theorem escape_bound (hk : KernelDecay M C N K) (ht : Convolution T K)
    (h : Enlarged P P' M a b) (hM : 0 < M) (hC : 0 ≤ C)
    (hd : Module.finrank ℝ X = 4) (q i : ℤ)
    (f : Data X) (hf : ∀ᵐ y, f y ≠ 0 → y ∈ annulus M i) :
    ‖escape (posOp (P q)) (T q) (posOp (P' q)) f‖ ≤
      loss X b * rate C a M N * decay (i-q)*‖f‖ := by
  let g := complement (posOp (P' q)) f
  have hs : ∀ᵐ y, g y ≠ 0 → y ∈ annulus M i ∧ (P' q).value y ≠ 1 := by
    filter_upwards [hf,complement_ae (P' q) f] with y hy hg
    intro hn
    have hn' : f y - (P' q).value y * f y ≠ 0 := by simpa only [g,hg] using hn
    exact ⟨hy (fun he => hn' (by simp [he])), fun he => hn' (by simp [he])⟩
  have hr := radius_pos hM i
  have hi : ∀ᵐ y, g y ≠ 0 → ‖y‖ ≤ 2*radius M i := by
    filter_upwards [hs] with y hy
    exact fun hn => (annulus_bounds hM (hy hn).1).2
  obtain ⟨hg,hu⟩ := ball_input (r:=2*radius M i) hd (by positivity) g hi
  have hp := rate_nonneg hC h.lower hM N
  have hm := mass_nonneg (X:=X)
  have hl := edge_pos hM i q
  have hv := hu.trans (mul_le_mul_of_nonneg_left
    (complement_bound (P' q) f) (by positivity))
  refine (hk.output ht h hM hC hd hg hs).trans ?_
  calc
    _ ≤ (rate C a M N / edgeRadius M i q^4 * (((2*radius M i)^2*mass X)*(2*‖f‖))) *
        ((b*radius M q)^2*mass X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
    _ = loss X b * rate C a M N *
        (radius M i^2 * radius M q^2 / edgeRadius M i q^4)*‖f‖ := by
      unfold loss
      ring
    _ = _ := by rw [ratio_eq hM,mul_div_assoc,div_self (pow_pos hl 4).ne',mul_one]

/-- The off-position family is square summable at the operator-input
level with a uniform M^(-N) constant, independent of the number of shells. -/
theorem off_position [Nontrivial X] (hk : KernelDecay M C N K) (ht : Convolution T K)
    (h : Enlarged P P' M a b) (hM : 0 < M) (hC : 0 ≤ C)
    (hd : Module.finrank ℝ X = 4) :
    Bessel (fun q => escape (posOp (P q)) (T q) (posOp (P' q)))
      (loss X b * rate C a M N * cost) := by
  let H := annulus_partition (X:=X) hM
  apply H.schur (mul_nonneg loss_nonneg (rate_nonneg hC h.lower hM N))
  intro q i f
  apply escape_bound hk ht h hM hC hd q i
  filter_upwards [H.piece_spec i f] with y hy
  intro hn
  by_contra hs
  exact hn (hy.trans (Set.indicator_of_notMem hs _))

end Flandrin.OpposingShell
