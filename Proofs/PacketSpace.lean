module
public import PacketTotal
public import Vacuum
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
def packetVec {d:ℕ} (z:Fin d→ℂ) := packetTensor (fun i=>hermitePacket (z i))
set_option maxHeartbeats 1200000 in
theorem packetVec_memLp {d:ℕ} (z:Fin d→ℂ) : MemLp (packetVec z) 2 volume := by
  have hC : Continuous (packetVec z) := by unfold packetVec packetTensor hermitePacket; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
  have hI (i:Fin d) : Integrable (fun x=>‖hermitePacket (z i) x‖^2) := by
    have h := (packets_overlap_integrable (z i) (z i)).norm
    simpa only [norm_mul,norm_conj,←sq] using h
  have ht : Integrable (fun x:Fin d→ℝ=>∏ i,‖hermitePacket (z i) (x i)‖^2) volume :=
    Integrable.fintype_prod (μ:=fun _:Fin d=>(volume:Measure ℝ)) (f:=fun (i:Fin d) (x:ℝ)=>‖hermitePacket (z i) x‖^2) hI
  simpa only [packetVec,packetTensor,norm_prod,Finset.prod_pow] using ht
abbrev PhysicalH (d:ℕ) := Lp ℂ 2 (volume:Measure (Fin d→ℝ))
def packetLp {d:ℕ} (z:Fin d→ℂ) : PhysicalH d := (packetVec_memLp z).toLp _
theorem packetLp_ae {d:ℕ} (z:Fin d→ℂ) : (packetLp z : (Fin d→ℝ)→ℂ)=ᵐ[volume]packetVec z := (packetVec_memLp z).coeFn_toLp
theorem packetLp_gram {d:ℕ} (z w:Fin d→ℂ) :
    ⟪packetLp w,packetLp z⟫ = (Real.sqrt Real.pi:ℂ)^d * ∏ i,Complex.exp (2*z i*conj (w i)) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x:Fin d→ℝ, ∏ i,hermitePacket (z i) (x i)*conj (hermitePacket (w i) (x i)) := by
      apply integral_congr_ae; filter_upwards [packetLp_ae z,packetLp_ae w] with x hx hy
      rw [hx,hy]; simp only [RCLike.inner_apply,packetVec,packetTensor,Finset.prod_mul_distrib,map_prod]
    _ = _ := by
      change (∫ x:Fin d→ℝ, _ ∂Measure.pi (fun _:Fin d=>(volume:Measure ℝ)))=_
      rw [integral_fintype_prod_eq_prod (μ:=fun _:Fin d=>(volume:Measure ℝ))
        (fun (i:Fin d) (x:ℝ)=>hermitePacket (z i) x*conj (hermitePacket (w i) x))]
      simp_rw [packets_overlap,real_half_power Real.pi_pos.le,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
theorem packetLp_dense (d:ℕ) : DenseRange (Finsupp.linearCombination ℂ (@packetLp d)) := by
  change Dense ((LinearMap.range (Finsupp.linearCombination ℂ (@packetLp d)) : Submodule ℂ (PhysicalH d)): Set (PhysicalH d))
  rw [Finsupp.range_linearCombination,Submodule.dense_iff_topologicalClosure_eq_top,←Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply actual_packet_total f (Lp.memLp f)
  intro z
  let w (i:Fin d):=conj (z i)
  have hv : packetLp w ∈ (Submodule.span ℂ (Set.range (@packetLp d))).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w,rfl⟩)
  have h := Submodule.inner_right_of_mem_orthogonal hv hf
  rw [MeasureTheory.L2.inner_def] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [packetLp_ae w] with x hx
  rw [hx]; simp [RCLike.inner_apply,w,packetVec,packetTensor,conj_hermitePacket,mul_comm]
#print axioms packetLp_gram
#print axioms packetLp_dense
end
end Flandrin
