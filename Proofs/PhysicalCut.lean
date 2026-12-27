module
public import WeakCluster
public import ComplexCut
public import Forms
public import Rotation
public import Phases

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter Set
open scoped ComplexInnerProductSpace Topology
noncomputable section
theorem wigner_packet_integrable {d:ℕ} (z w:Fin d→ℂ) : Integrable (wignerPhase (packetLp z) (packetLp w)) (phaseVolume d) := by
  let F (i:Fin d) := phasePlane (z i) (w i)
  have hi : Integrable (fun x:PhaseX d=>∏i,F i (x i)) (phaseVolume d) := Integrable.fintype_prod (fun i=>phasePlane_L1 (z i) (w i))
  apply hi.congr; apply Eventually.of_forall; intro x
  unfold wignerPhase
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,←wigner_hilbert _ _ _ _ (packetLp_ae z) (packetLp_ae w)]
  unfold packetVec; rw [wignerN_product]; rfl
def representsCut {d:ℕ} (E:Set (PhaseX d)) (A:PhysicalH d→L[ℂ]PhysicalH d) : Prop :=
  ∀F G,Integrable (wignerPhase F G) (phaseVolume d)→(∫x in E,wignerPhase F G x ∂phaseVolume d)=⟪G,A F⟫
theorem representsCut_unique {d:ℕ} {E:Set (PhaseX d)} {A B:PhysicalH d→L[ℂ]PhysicalH d} (ha:representsCut E A) (hb:representsCut E B) : A=B := by
  let I:=ContinuousLinearMap.id ℂ (PhysicalH d)
  have hk (z w:Fin d→ℂ) : ⟪I (packetLp w),A (packetLp z)⟫=⟪I (packetLp w),B (packetLp z)⟫ := by
    exact (ha _ _ (wigner_packet_integrable z w)).symm.trans (hb _ _ (wigner_packet_integrable z w))
  apply ContinuousLinearMap.ext; intro F
  exact ext_inner_left ℂ (fun G=>packet_bipair_ext I A I B hk F G)
theorem actual_exhausted_cut {d:ℕ} (Q R:PhaseX d→ℝ) (hq:Measurable Q) (hr:Measurable R) (hR:∀x,0≤R x)
    (h:∀n,∃A:PhysicalH d→L[ℂ]PhysicalH d,‖A‖≤1 ∧ representsCut (regularCut Q R n) A) :
    ∃!A:PhysicalH d→L[ℂ]PhysicalH d,‖A‖≤1 ∧ representsCut {x|Q x≤0} A := by
  choose A hn ha using h
  obtain ⟨L,hL,hW⟩:=contraction_cluster A hn
  have he : representsCut {x|Q x≤0} L := by
    intro F G hF
    have hc:=complexCut_integral Q R (wignerPhase F G) hq hr hR hF
    have h0 (n:ℕ) := ha n F G hF
    simp_rw [h0] at hc
    exact tendsto_nhds_unique (hc.mono_left tailUltra_le) (hW F G)
  exact ⟨L,⟨hL,he⟩,fun B hB=>representsCut_unique hB.2 he⟩
#print axioms actual_exhausted_cut
end
end Flandrin
