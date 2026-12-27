module
public import Localization
public import Mass

@[expose] public section
namespace Flandrin
open MeasureTheory Filter Set Matrix
open scoped Matrix ComplexInnerProductSpace Topology
noncomputable section
/-- Sharpness is a class statement. Each fixed bounded positive ellipsoid
actually has norm strictly between zero and one. -/
theorem ellipsoid_class_sharp (b:ℝ) (hb:b<1) :
    ∃ (R:ℝ) (A:PhysicalH 1→L[ℂ]PhysicalH 1),0<R ∧ b<‖A‖ ∧ ‖A‖<1 ∧
    (∀F G,(∫x in phaseCut (fun _:Fin 1=>(1:ℝ)) R,wignerPhase F G x ∂phaseVolume 1)=⟪G,A F⟫) := by
  let a:Fin 1→ℝ:=fun _=>1
  have ha : ∀i,0<a i := fun _=>zero_lt_one
  have hh:∀ᶠ R:ℝ in atTop,b<vacuumMass a R := (vacuumMass_tendsto_one a ha).eventually (Ioi_mem_nhds hb)
  obtain ⟨R,hR,hr⟩:=((eventually_gt_atTop (0:ℝ)).and hh).exists
  obtain ⟨A,hA,hN,_⟩:=diagonal_physical_norm_unique a ha R hR
  refine ⟨R,A,hR,hN.symm ▸ hr,hN.symm ▸ (vacuumMass_pos_lt_one a ha R hR).2,?_⟩
  simpa [a] using hA
#print axioms ellipsoid_class_sharp
end
end Flandrin
