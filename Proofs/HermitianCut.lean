module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhysicalCut
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter Set Matrix
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000 in
/-- Hermitian symmetry is pointwise, by changing the sign of the lag. -/
theorem wigner_conj_swap {d:ℕ} (F G:PhysicalH d) (x:PhaseX d) :
    conj (wignerPhase F G x)=wignerPhase G F x := by
  let q:=qCoord x
  let p:=pCoord x
  let raw (f g:PhysicalH d) (u:Fin d→ℝ) := Complex.exp (∑i,-(I*(u i)*(p i))) *
    f (fun i=>q i+u i/2)*conj (g (fun i=>q i-u i/2))
  have hp (u:Fin d→ℝ) : conj (raw F G u)=raw G F (-u) := by
    have hp₁ : (fun i=>q i+(-u) i/2)=(fun i=>q i-u i/2) := by funext i; simp [sub_eq_add_neg,neg_div]
    have hp₂ : (fun i=>q i-(-u) i/2)=(fun i=>q i+u i/2) := by funext i; simp [neg_div]
    have hz : conj (Complex.exp (∑i,-(I*(u i)*(p i))))=Complex.exp (∑i,-(I*((-u) i)*(p i))) := by
      rw [←Complex.exp_conj,map_sum]
      congr 1; apply Finset.sum_congr rfl; intro i hi
      simp only [map_neg,map_mul,conj_I,conj_ofReal,Pi.neg_apply,ofReal_neg]; ring
    unfold raw; rw [map_mul,map_mul,hz,hp₁,hp₂,RCLike.conj_conj]; ring
  change conj (((1/(2*(Real.pi:ℂ)))^d)*(∫u:Fin d→ℝ,raw F G u))=
    ((1/(2*(Real.pi:ℂ)))^d)*(∫u:Fin d→ℝ,raw G F u)
  rw [map_mul,map_pow,map_div₀,map_one,map_mul,map_ofNat,conj_ofReal,←integral_conj]
  congr 1
  calc ∫ u:Fin d→ℝ,conj (raw F G u) = ∫ u:Fin d→ℝ,raw G F (-u) :=
         integral_congr_ae (Eventually.of_forall hp)
       _ = ∫u:Fin d→ℝ,raw G F u := integral_neg_eq_self (raw G F) volume
theorem representsCut_selfadjoint {d:ℕ} {E:Set (PhaseX d)} {A:PhysicalH d→L[ℂ]PhysicalH d}
    (hA:representsCut E A) : IsSelfAdjoint A := by
  change star A=A; rw [ContinuousLinearMap.star_eq_adjoint]
  let I:=ContinuousLinearMap.id ℂ (PhysicalH d)
  have H (z w:Fin d→ℂ) : ⟪I (packetLp w),A.adjoint (packetLp z)⟫=⟪I (packetLp w),A (packetLp z)⟫ := by
    change ⟪packetLp w,A.adjoint (packetLp z)⟫=⟪packetLp w,A (packetLp z)⟫
    rw [ContinuousLinearMap.adjoint_inner_right,←inner_conj_symm,←hA _ _ (wigner_packet_integrable w z),←integral_conj,
      ←hA _ _ (wigner_packet_integrable z w)]
    apply integral_congr_ae; exact Eventually.of_forall fun x=>wigner_conj_swap _ _ x
  apply ContinuousLinearMap.ext; intro F
  exact ext_inner_left ℂ (fun G=>packet_bipair_ext I A.adjoint I A H F G)
#print axioms wigner_conj_swap
#print axioms representsCut_selfadjoint
end
end Flandrin
