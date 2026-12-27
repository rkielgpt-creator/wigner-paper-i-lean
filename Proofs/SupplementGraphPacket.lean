module
public import SupplementGraphEntire

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

def ray (z : Fin d → ℂ) (t : ℝ) := packetLp (fun i => (t:ℂ) * z i)

theorem packet_real {u : ℂ → Fin d → ℂ} (hu : Differentiable ℂ u) :
    ContDiff ℝ 2 (fun t : ℝ => packetLp (u t)) :=
  ((entire_packet hu).contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff

theorem ray_diff (z : Fin d → ℂ) : Differentiable ℝ (ray z) :=
  (packet_real (u := fun t i => t * z i) (by fun_prop)).differentiable (by decide)

def xPacket (z : Fin d → ℂ) : FockH d :=
  bargmann d ((d:ℂ) • packetLp z + (2:ℂ) • deriv (ray z) 1)

theorem ray_coord (z : Fin d → ℂ) (k : OccupationDot d) (t : ℝ) :
    coordB k (ray z t) = (t:ℂ)^(∑ i,k i) * coordB k (packetLp z) := by
  simp only [ray,coordB_apply,bargmann_packet]
  change (Real.sqrt (gramMass d) : ℂ) * gammaCoeff (fun i => (t:ℂ)*z i) k =
    _ * ((Real.sqrt (gramMass d) : ℂ) * gammaCoeff z k)
  unfold gammaCoeff
  simp_rw [mul_pow,←mul_assoc,mul_right_comm _ ((t:ℂ)^_) _,mul_assoc]
  rw [←Finset.prod_pow_eq_pow_sum, ←mul_assoc, mul_comm _ (Real.sqrt (gramMass d) : ℂ),
    mul_assoc, ←Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => by ring)

theorem rd_coord (z : Fin d → ℂ) (k : OccupationDot d) :
    coordB k (deriv (ray z) 1) = ((∑ i,k i : ℕ):ℂ) * coordB k (packetLp z) := by
  have h := ((coordB k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 1
    (ray_diff z 1).hasDerivAt
  apply h.unique
  change HasDerivAt (fun t => coordB k (ray z t)) _ _
  simp_rw [ray_coord]
  simpa using (((hasDerivAt_id' (1:ℝ)).ofReal_comp.pow (∑ i,k i)).mul_const
    (coordB k (packetLp z)))

theorem xPacket_apply (z : Fin d → ℂ) (k : OccupationDot d) :
    xPacket z k = (oscillatorWeightDot d k:ℂ) * coordB k (packetLp z) := by
  change coordB k _ = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,rd_coord]
  unfold oscillatorWeightDot
  push_cast
  ring

theorem embed_packet (hd : 0 < d) (z : Fin d → ℂ) : embed hd (xPacket z) = packetLp z := by
  apply (synth d).symm.injective
  rw [embed_apply,(synth d).symm_apply_apply]
  ext k
  change _ = coordB k (packetLp z)
  rw [oscillatorGraphEmbeddingDot,spectralGraphEmbedding_apply_dot,xPacket_apply]
  have hp := oscillatorWeight_ge_one_dot d hd k
  have hn : (oscillatorWeightDot d k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  simp [hn]

#print axioms embed_packet
end Flandrin.Graph
