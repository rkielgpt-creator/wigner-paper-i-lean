module
public import Quarter
public import Weyl

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace
noncomputable section
theorem packet_bipair_ext {d:ℕ} (A B C D:PhysicalH d →L[ℂ] PhysicalH d)
    (h:∀z w,⟪A (packetLp w),B (packetLp z)⟫=⟪C (packetLp w),D (packetLp z)⟫) :
    ∀F G,⟪A G,B F⟫=⟪C G,D F⟫ := by
  have hd : Dense (Submodule.span ℂ (range (@packetLp d)):Set (PhysicalH d)) := by
    rw [←Finsupp.range_linearCombination]; exact packetLp_dense d
  have h1 (w:Fin d→ℂ) : (innerSL ℂ (A (packetLp w))).comp B=(innerSL ℂ (C (packetLp w))).comp D := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨z,rfl⟩; exact h z w
  intro F G
  have h2 : (innerSLFlip ℂ (B F)).comp A=(innerSLFlip ℂ (D F)).comp C := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨w,rfl⟩; exact DFunLike.congr_fun (h1 w) F
  exact DFunLike.congr_fun h2 G
theorem wigner_quarterTurn {d:ℕ} (F G:PhysicalH d) (q p:Fin d→ℝ) :
    wignerN (quarterTurn d F) (quarterTurn d G) q p=wignerN F G p (-q) := by
  let U:PhysicalH d→L[ℂ]PhysicalH d := (quarterTurn d).toLinearIsometry.toContinuousLinearMap
  let A:PhysicalH d→L[ℂ]PhysicalH d := (phaseReflect q p).toContinuousLinearMap.comp U
  let C := (phaseReflect p (-q)).toContinuousLinearMap
  let D := ContinuousLinearMap.id ℂ (PhysicalH d)
  have h0 : ((Real.pi:ℂ)⁻¹)^d≠0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h (z w:Fin d→ℂ) : ⟪A (packetLp w),U (packetLp z)⟫=⟪C (packetLp w),D (packetLp z)⟫ := by
    change ⟪phaseReflect q p (quarterTurn d (packetLp w)),quarterTurn d (packetLp z)⟫=_
    rw [quarterTurn_packet,quarterTurn_packet]
    apply mul_left_cancel₀ h0
    rw [←wigner_hilbert _ _ _ _ (packetLp_ae (turnParam z)) (packetLp_ae (turnParam w)) q p]
    change _ = ((Real.pi:ℂ)⁻¹)^d*⟪phaseReflect p (-q) (packetLp w),packetLp z⟫
    rw [←wigner_hilbert _ _ _ _ (packetLp_ae z) (packetLp_ae w) p (-q)]
    exact turn_raw_packets z w q p
  rw [wigner_hilbert _ _ _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl q p,
      wigner_hilbert F G F G Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl p (-q)]
  exact congrArg (fun x:ℂ=>((Real.pi:ℂ)⁻¹)^d*x) (packet_bipair_ext A U C D h F G)
#print axioms wigner_quarterTurn
end
end Flandrin
