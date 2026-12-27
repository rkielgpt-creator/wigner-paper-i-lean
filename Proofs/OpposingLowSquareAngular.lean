module
public import OpposingLowScalarReduction

@[expose] public section

/-! A bound for scalar energy pairings with a common input and freely
chosen output tests transfers through the harmonic expansion. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {D : ℝ} {I : Finset ℤ}

def SquarePair (I : Finset ℤ) (F : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ) (D : ℝ) :=
  0 ≤ D ∧ ∀ (ℓ : ℕ) (v : ℤ → positiveEnergy) (f : positiveEnergy),
    ‖∑ i ∈ I, F i ℓ (v i) f‖ ≤ D * (√(∑ i ∈ I, ‖v i‖^2) * ‖f‖)

theorem harmonic_square_root (v : ℤ → Data Four) (I : Finset ℤ) (N : Finset HarmonicLabel) :
    √(∑ n ∈ N, (√(∑ i ∈ I, ‖radialCoeff (v i) n‖^2))^2) ≤ √(∑ i ∈ I, ‖v i‖^2) := by
  have hs (n : HarmonicLabel) : 0 ≤ ∑ i ∈ I, ‖radialCoeff (v i) n‖^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [Real.sq_sqrt (hs _)]
  rw [Finset.sum_comm]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact (harmonicCopy_orthogonal.norm_sum (modeCoeff harmonicCopy (v i)) N).symm.trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (modeCoeff_bessel harmonicCopy_orthogonal (v i) N) _)

theorem harmonic_square_bound (v : ℤ → Data Four) (f : Data Four)
    {F : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}
    {z : ℤ → ℂ} (h : SquarePair I F D)
    (hz : ∀ i ∈ I, HasSum (fun n : HarmonicLabel => F i n.1
      (modeCoeff harmonicCopy (v i) n) (modeCoeff harmonicCopy f n)) (z i)) :
    ‖∑ i ∈ I, z i‖ ≤ D * (√(∑ i ∈ I, ‖v i‖^2) * ‖f‖) := by
  have hh : HasSum (fun n : HarmonicLabel => ∑ i ∈ I, F i n.1
      (modeCoeff harmonicCopy (v i) n) (modeCoeff harmonicCopy f n)) (∑ i ∈ I, z i) :=
    hasSum_sum (f := fun i (n : HarmonicLabel) => F i n.1
      (modeCoeff harmonicCopy (v i) n) (modeCoeff harmonicCopy f n)) (a:=z) hz
  apply le_of_tendsto hh.norm
  apply Eventually.of_forall
  intro N
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ =>
    h.2 n.1 (fun i => modeCoeff harmonicCopy (v i) n) (modeCoeff harmonicCopy f n))).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ h.1
  exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
    (mul_le_mul (harmonic_square_root v I N) (radialCoeff_root f N)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Flandrin.OpposingTemporal.Stationary.Low
