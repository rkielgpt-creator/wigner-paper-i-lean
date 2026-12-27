module
public import OpposingLowCartesianBlock

@[expose] public section

/-! Operator norm bound for the joint harmonic synthesis of the dyadic
large-detuning blocks. Only the dyadic sum remains finite. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local Filter
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace Topology

variable {a b K C R D : ℝ} {A : Params → ℕ → Operator ℝ} {T : Params → Operator Four}
variable {w : ℕ} {B : ℤ → Operator Four} {Q : ℤ → Symbol Four}

def cartesianTerm (T : Params → Operator Four) (B : ℤ → Operator Four)
    (Q : ℤ → Symbol Four) (R : ℝ) (p : Triple) : Operator Four :=
  (synthesisOp B Q p.1).comp (T (dyadicParams R p))

theorem cartesian_partial_tendsto (I : Finset Triple)
    (ht : ∀ p ∈ I, CartesianBlock (A (dyadicParams R p)) (T (dyadicParams R p)))
    (x : Data Four) (B : ℤ → Operator Four) (Q : ℤ → Symbol Four) :
    Tendsto (fun J : Finset HarmonicLabel => ∑ p ∈ I,
      fieldBlock A B Q J harmonicVector (radialCoeff x) R Sigma.fst p)
      atTop (𝓝 ((∑ p ∈ I, cartesianTerm T B Q R p) x)) := by
  rw [op_sum_apply]
  apply tendsto_finsetSum
  intro p hp
  exact ((synthesisOp B Q p.1).continuous.tendsto _).comp ((ht p hp).expansion x)

theorem EnergyBlocks.cartesian_sum (h : EnergyBlocks a b K C A)
    (ht : ∀ s, LargeDetuning K s → CartesianBlock (A s) (T s))
    (hQ : Overlap Q D) (hB : Left B Q) (hw : b ≤ a*2^w) (hK : 1 ≤ K)
    (hR : 0 < R) (I : Finset Triple) (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p)) :
    ‖∑ p ∈ I, cartesianTerm T B Q R p‖ ≤ D*C*overlapFactor w*ratioCost*gridCost := by
  have hc := h.bound
  have hd := hQ.nonneg
  have hov : 0 ≤ overlapFactor w := sqrt_nonneg _
  have hr := ratioCost_nonneg
  have hg := gridCost_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine le_of_tendsto (cartesian_partial_tendsto I (fun p hp => ht _ (hf p hp)) x B Q).norm ?_
  apply Eventually.of_forall
  intro J
  have ho : OrthogonalFactors J harmonicVector :=
    fun _ _ _ _ hij => harmonicVector_orthonormal.inner_eq_zero hij
  have hp : PositiveInput J (radialCoeff x) :=
    fun i _ => positiveEnergy_ae (modeCoeff harmonicCopy x i)
  refine (h.sum_field hQ hB ho hp hw hK hR Sigma.fst I hf).trans ?_
  have hm : ‖liftedField J harmonicVector (radialCoeff x)‖ ≤ ‖x‖ := harmonicCopy_field J x
  exact (show D*C*overlapFactor w*‖liftedField J harmonicVector (radialCoeff x)‖*
    ratioCost*gridCost = D*C*overlapFactor w*ratioCost*gridCost*
    ‖liftedField J harmonicVector (radialCoeff x)‖ by ring).trans_le
    (mul_le_mul_of_nonneg_left hm (by positivity))

end Flandrin.OpposingTemporal.Stationary.Low
