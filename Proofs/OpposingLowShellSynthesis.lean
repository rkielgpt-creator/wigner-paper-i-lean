module
public import OpposingLowLiteralOperator

@[expose] public section

/-! Synthesis with the physical radial energy on the input and a
possibly different Hilbert space on the output. In particular the
target may be the Cartesian model with a Fourier cutoff at scale q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open ContinuousLinearMap
open scoped ContDiff Interval Topology

variable {a b c d r S p M D : ℝ} {w : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem energyWindow_overlap (ha : 0 < a) (hS : 0 < S) (hp : 1 < p) (hw : b ≤ a*p^w) :
    Overlap (fun i : ℤ => energyWindow a b (S*p^i)) (overlapFactor w) := by
  have h : Shells (fun i : ℤ => energyWindow a b (S*p^i)) id (S*a) p w := by
    intro i x hx
    have hm : x ∈ Icc (S*p^i*a) (S*p^i*b) := by
      by_contra hn
      exact hx (by simp [energyWindow,hn])
    have hpos : 0 < p := zero_lt_one.trans hp
    exact ⟨by rw [mul_right_comm]; exact hm.1,
      hm.2.trans ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ S*p^i)).trans_eq
        (by ring))⟩
  exact h.overlap (by positivity) hp

/-- The input window is supplied by the kernel itself. The contractions
Uᵢ may map each harmonic to a different realization in the target. -/
theorem energy_synthesis (I : Finset ℤ) (ha : 0 < a) (hS : 0 < S)
    (hp : 1 < p) (hw : b ≤ a*p^w) {A : ℤ → Operator ℝ}
    {U : ℤ → Data ℝ →L[ℂ] E} {B : ℤ → E →L[ℂ] E}
    (hU : ∀ i ∈ I, ‖U i‖ ≤ 1) (hB : Bessel (fun i => adjoint (B i)) D)
    (hM : 0 ≤ M) (hn : ∀ i ∈ I, ‖A i‖ ≤ M)
    (hi : ∀ i ∈ I, (A i).comp (posOp (energyWindow a b (S*p^i))) = A i) :
    ‖∑ i ∈ I, (B i).comp ((U i).comp (A i))‖ ≤ D*M*overlapFactor w := by
  let P := fun i : ℤ => posOp (energyWindow a b (S*p^i))
  have he : Bessel P (overlapFactor w) :=
    (energyWindow_overlap ha hS hp hw).analysis (LinearIsometryEquiv.refl ℂ (Data ℝ))
  refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hB.nonneg hM) he.nonneg) ?_
  intro x
  rw [show (∑ i ∈ I, (B i).comp ((U i).comp (A i))) x =
    ∑ i ∈ I, B i (U i (A i x)) from
    map_sum (ContinuousLinearMap.apply ℂ E x)
      (fun i => (B i).comp ((U i).comp (A i))) I]
  have hs : ∑ i ∈ I, ‖U i (A i x)‖^2 ≤ (M*(overlapFactor w*‖x‖))^2 := by
    calc
      _ ≤ ∑ i ∈ I, (M*‖P i x‖)^2 := Finset.sum_le_sum fun i h => by
        have hx : A i (P i x) = A i x := congrArg (fun T : Operator ℝ => T x) (hi i h)
        have hu := (U i).le_of_opNorm_le (hU i h) (A i x)
        rw [one_mul] at hu
        have hv := (A i).le_of_opNorm_le (hn i h) (P i x)
        rw [hx] at hv
        exact pow_le_pow_left₀ (norm_nonneg _) (hu.trans hv) _
      _ = M^2 * ∑ i ∈ I, ‖P i x‖^2 := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ M^2 * (overlapFactor w*‖x‖)^2 :=
        mul_le_mul_of_nonneg_left (he.square _ _) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hr := (Real.sqrt_le_sqrt hs).trans_eq
    (Real.sqrt_sq (mul_nonneg hM (mul_nonneg he.nonneg (norm_nonneg _))))
  refine (synthesis hB I (fun i => U i (A i x))).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hr hB.nonneg

end Flandrin.OpposingTemporal.Stationary.Low
