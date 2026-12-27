module
public import Localization
public import VacShape

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace
noncomputable section
def gaussProf {d:ℕ} (x:PhaseX d) : ℂ := ((Real.sqrt Real.pi:ℂ)/Real.pi)^d*(Real.exp (-(∑i:Fin d,((x i).1^2+(x i).2^2))):ℂ)
set_option maxHeartbeats 1800000 in
theorem vacuum_wigner_physical {d:ℕ} (x:PhaseX d) : wignerPhase (packetLp 0) (packetLp 0) x=gaussProf x := by
  unfold wignerPhase
  rw [wigner_hilbert _ _ (packetLp 0) (packetLp 0) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl,
    ←wigner_hilbert (packetVec 0) (packetVec 0) (packetLp 0) (packetLp 0) (packetLp_ae 0) (packetLp_ae 0)]
  exact vacuum_wigner_gaussian _ _
theorem transport_localization {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R)
    (T:PhaseX (d+1)→PhaseX (d+1)) (hm:MeasurePreserving T (phaseVolume (d+1)) (phaseVolume (d+1)))
    (he:MeasurableEmbedding T) (U:PhysicalH (d+1)≃ₗᵢ[ℂ]PhysicalH (d+1))
    (hU:∀F G x,wignerPhase (U F) (U G) x=wignerPhase F G (T x)) :
    ∃ (L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)) (g:PhysicalH (d+1)),
    (∀F G,(∫ x in T ⁻¹' phaseCut (fun i=>(a i)⁻¹) R, wignerPhase F G x ∂phaseVolume (d+1))=⟪G,L F⟫) ∧
    ‖L‖=vacuumMass a R ∧ L g=(vacuumMass a R:ℂ)•g ∧ (∀x,wignerPhase g g x=gaussProf (T x)) ∧
    ∀f,‖L f‖=vacuumMass a R*‖f‖ → ∃c:ℂ,f=c•g := by
  obtain ⟨A,hA,hN,hv,hu⟩:=diagonal_physical_norm_unique a ha R hR
  let L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1):=(U:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)).comp (A.comp (U.symm:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)))
  have hl (f:PhysicalH (d+1)) : L f=U (A (U.symm f)) := rfl
  refine ⟨L,U (packetLp 0),?_,?_,?_,?_,?_⟩
  · intro F G
    have hw (x) : wignerPhase F G x=wignerPhase (U.symm F) (U.symm G) (T x) := by simpa using hU (U.symm F) (U.symm G) x
    simp_rw [hw]
    rw [hm.setIntegral_preimage_emb he (wignerPhase (U.symm F) (U.symm G)),hA,hl]
    simpa using (U.inner_map_map (U.symm G) (A (U.symm F))).symm
  · calc
      _=‖A.comp (U.symm:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1))‖ := ContinuousLinearMap.opNorm_linearIsometryEquiv_comp U _
      _=‖A‖ := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv A U.symm
      _=_ := hN
  · rw [hl,U.symm_apply_apply,hv,U.map_smul]
  · intro x; rw [hU,vacuum_wigner_physical]
  · intro f h
    rw [hl,U.norm_map] at h
    obtain ⟨c,hc⟩:=hu (U.symm f) (by simpa using h)
    exact ⟨c,by simpa using congrArg U hc⟩
#print axioms transport_localization
end
end Flandrin
