module
public import SupplementGraphVacuum

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
theorem phase_split (d : ℕ) : MeasurePreserving (splitP d) (phaseVolume d) volume := by
  exact (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : JIx d => ℝ)).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ => volume) (fun _ => volume))

def carrier (d : ℕ) :=
  ((1/(2*(π:ℂ))) * (((π:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)))^d

def packetExp (z w : Params d) (x : Phase d) :=
  ∑ i, (-(x (.inl i):ℂ)^2-(x (.inr i):ℂ)^2+
    2*((x (.inl i):ℂ)-I*x (.inr i))*z i+2*((x (.inl i):ℂ)+I*x (.inr i))*conj (w i)-
      2*z i*conj (w i))

def wave (z w : Params d) (x : Phase d) := carrier d * Complex.exp (packetExp z w x)

theorem wave_eq (z w : Params d) (x : Phase d) :
    wave z w x = wg (packetLp z) (packetLp w) x := by
  rw [wg,wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,
    ←wigner_hilbert _ _ _ _ (packetLp_ae z) (packetLp_ae w),packetVec,packetVec,wignerN_packets]
  rw [wave,carrier,packetExp,Complex.exp_sum,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rfl

theorem wave_integrable (z w : Params d) : Integrable (wave z w) := by
  apply (phase_split d).integrable_comp_emb
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding |>.mp
  exact (wigner_packet_integrable z w).congr (Eventually.of_forall fun x => (wave_eq z w (splitP d x)).symm)

def phaseFactor (L : Mat d) (x : Phase d) :=
  Complex.exp (-I*(qdot L x x:ℂ))

theorem phaseFactor_norm (L : Mat d) (x : Phase d) : ‖phaseFactor L x‖ = 1 := by
  simp [phaseFactor,Complex.norm_exp]

theorem phaseFactor_cont (L : Mat d) : Continuous (phaseFactor L) := by
  unfold phaseFactor qdot Matrix.mulVec dotProduct
  fun_prop

def element (L : Mat d) (z w : Params d) := ∫ x, phaseFactor L x * wave z w x

theorem element_integrable (L : Mat d) (z w : Params d) :
    Integrable (fun x => phaseFactor L x * wave z w x) :=
  (wave_integrable z w).bdd_mul (c := 1) (phaseFactor_cont L).aestronglyMeasurable
    (Eventually.of_forall fun x => (phaseFactor_norm L x).le)

#print axioms wave_integrable
end Flandrin.Graph
