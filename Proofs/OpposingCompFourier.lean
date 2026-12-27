module
public import OpposingCompDouble

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open Flandrin.OpposingCutoff.Small (Four)
open ContinuousLinearMap
variable {M C x y z : ℝ} {T : Finset Triple}
variable {U : ℕ → positiveEnergy →ₗᵢ[ℂ] Data Four} {m : ℤ → Symbol Four}

def liftMode (V : positiveEnergy →ₗᵢ[ℂ] Data Four) : Data ℝ →L[ℂ] Data Four :=
  V.toContinuousLinearMap.comp energyCut

theorem liftMode_norm (V : positiveEnergy →ₗᵢ[ℂ] Data Four) : ‖liftMode V‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  change ‖V (energyCut f)‖ ≤ _
  rw [V.norm_map]
  exact (energyCut.le_opNorm f).trans (mul_le_mul_of_nonneg_right energyCut_norm (norm_nonneg _))

def inputFourier (U : ℕ → positiveEnergy →ₗᵢ[ℂ] Data Four) (m : ℤ → Symbol Four)
    (n : ℕ) (j : ℤ) : Operator ℝ :=
  (adjoint (liftMode (U n))).comp ((freqOp (m j)).comp (liftMode (U n)))

theorem inputFourier_overlap (U : ℕ → positiveEnergy →ₗᵢ[ℂ] Data Four) (hm : Overlap m z)
    (n : ℕ) : Bessel (inputFourier U m n) z := by
  let V := liftMode (U n)
  have h := hm.analysis (pl Four)
  have hv : ‖V‖ ≤ 1 := liftMode_norm _
  have ha : ‖adjoint V‖ ≤ 1 := by rwa [adjoint.norm_map]
  refine ⟨h.nonneg,?_⟩
  intro s f
  have h₁ : ‖V f‖ ≤ ‖f‖ := (V.le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hv (norm_nonneg f))
  refine le_trans ?_ ((h.square s (V f)).trans
    (pow_le_pow_left₀ (mul_nonneg h.nonneg (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ h.nonneg) _))
  apply Finset.sum_le_sum
  intro j _
  let u := (m j).cutoff (pl Four) (V f)
  exact pow_le_pow_left₀ (norm_nonneg _) (((adjoint V).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (norm_nonneg u))) _

def selected (M a b c d : ℝ) (U : ℕ → positiveEnergy →ₗᵢ[ℂ] Data Four)
    (m : ℤ → Symbol Four) (A : Triple → ℕ → Operator ℝ)
    (p : Triple) (n : ℕ) (v f : positiveEnergy) :=
  ⟪posOp (defect M c d p.2.2) (v:Data ℝ),
    A p n (radial M a b p.2.2 p.1 (inputFourier U m n p.2.2 (f:Data ℝ)))⟫_ℂ

/-- Uniform over finite triple selections and normalized harmonic embeddings.
The input Fourier and position analysis and the output defect localization
occur in the order of §6.8. -/
theorem selected_square {a b c d t : ℝ} {w u : ℕ} (hM : 0 < M) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : b ≤ a*4^w) (hc : 0 < c) (ht : d ≤ c*4^w)
    (U : ℕ → positiveEnergy →ₗᵢ[ℂ] Data Four)
    (ht' : 0 < t) (hm : Shells m (fun X => ‖X‖) (t*√M) 2 u)
    (I : Finset ℤ) {A : Triple → ℕ → Operator ℝ}
    (h : ∀ p ∈ T, ∀ (n : ℕ), 1 ≤ n → ‖A p n‖ ≤ C * gain n (dyadicParams M p).kappa) :
    SquarePair I (orderPair T (selected M a b c d U m A))
      (C*gainCost*(((w:ℝ)+1)*overlapFactor u)) := by
  refine radial_square hM hC ha hw hc ht
    (inputFourier_overlap U (hm.overlap (by positivity) (by norm_num))) I ?_
  intro p hp n hn v f
  unfold selected
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((A p n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h p hp n hn) (norm_nonneg _))) (norm_nonneg _)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

