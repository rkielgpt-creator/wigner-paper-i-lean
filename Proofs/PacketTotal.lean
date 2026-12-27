module
public import Total
public import WignerN
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace Flandrin
open Complex MeasureTheory WithLp
open scoped RealInnerProductSpace BigOperators
noncomputable section
def imagFreq {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℂ := -I*(Real.pi:ℂ)*ξ i
theorem imaginary_packet {d : ℕ} (ξ x : EuclideanSpace ℝ (Fin d)) :
    packetTensor (fun i => hermitePacket (imagFreq ξ i)) (ofLp x) =
      ((Real.exp (Real.pi^2 * ‖ξ‖^2):ℝ):ℂ) *
      (Complex.exp (((-2*Real.pi*⟪x,ξ⟫:ℝ):ℂ)*I)*vacuumWindow x) := by
  unfold packetTensor hermitePacket vacuumWindow imagFreq
  rw [←Complex.exp_sum,Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ 
  ring_nf; simp [Complex.I_sq] <;> ring
/-- Actual Hermite generating packets (not just abstract modulation vectors)
are total against arbitrary L² wavefunctions in coordinate space. -/
theorem actual_packet_total {d:ℕ} (f : (Fin d→ℝ)→ℂ) (hf : MemLp f 2 volume)
    (ho : ∀ z:Fin d→ℂ,(∫ x,packetTensor (fun i => hermitePacket (z i)) x * f x)=0) :
    ∀ᵐ x, f x=0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf' : MemLp (f ∘ (ofLp (p:=2))) 2 volume := hf.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))
  have hz := modulated_vacuum_total (f ∘ (ofLp (p:=2))) hf' (by
    intro ξ
    have h := ho (imagFreq ξ)
    rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding)] at h
    change (∫ x:E, packetTensor (fun i => hermitePacket (imagFreq ξ i)) (ofLp x) * f (ofLp x))=0 at h
    simp_rw [imaginary_packet,mul_assoc,integral_const_mul] at h
    simpa only [Function.comp_apply,mul_assoc] using (mul_eq_zero.mp h).resolve_left (by simp))
  exact (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae hz
#print axioms actual_packet_total
end
end Flandrin
