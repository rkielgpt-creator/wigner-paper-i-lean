module
public import SupplementGraphSingle

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open FixedCount WignerPaperIFixedPacket
open scoped Matrix

theorem lift_ext {U V : Lift d} (h : ∀ z w, matrixElement U z w = matrixElement V z w) :
    U = V := by
  apply LinearIsometryEquiv.ext
  intro F
  apply ext_inner_left ℂ
  intro G
  exact packet_bipair_ext (ContinuousLinearMap.id ℂ _) U.toContinuousLinearEquiv.toContinuousLinearMap
    (ContinuousLinearMap.id ℂ _) V.toContinuousLinearEquiv.toContinuousLinearMap h F G

theorem physical_zero : physical (0:Mat d) = LinearIsometryEquiv.refl ℂ (PhysicalH d) := by
  have h := physical_calibrated (L := (0:Mat d)) (by simp [Matrix.IsSymm]) (by simp)
  apply lift_ext
  intro z w
  rw [←h.packet,element_zero]
  simp [factor]

theorem packet_schwartz (z : Params d) : IsSchwartzWave (packetLp z) := by
  let f := tensorPi d (fun i => packetSchwartz (1/2) (by norm_num) (2*z i) (-(z i)^2))
  refine ⟨f,?_⟩
  apply Lp.ext
  filter_upwards [f.coeFn_toLp (p:=2) two_ne_zero volume,packetLp_ae z] with x hx hy
  rw [hx,hy]
  unfold f
  rw [tensorPi_apply,packetVec,packetTensor]
  apply Finset.prod_congr rfl
  intro i _
  change packetGaussian _ _ _ _ = _
  rw [packetGaussian,hermitePacket]
  congr 1
  push_cast
  ring

theorem Frame.axis_eq {Q : Mat d} (f : Frame Q) (hs : Q.IsSymm) (t : ℝ) :
    physical (t • Q) = f.axis t := by
  have hi : IsUnit (1-paperJ d * (t • Q)).det := by
    rw [cayley_det_sign (hs.smul t),f.det_eq]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (f.factor_pos _).ne')
  have h := physical_calibrated (hs.smul t) hi
  apply lift_ext
  intro z w
  rw [←h.packet,Flandrin.Graph.factor,f.det_eq,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (f.factor_pos _).le]
  rw [element,←(phase_split d).integral_comp
    (splitP d).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  refine Eq.trans ?_ (f.axis_pair t (packet_schwartz z) (packet_schwartz w))
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [wave_eq]
  congr 1
  rw [phaseFactor,qdot_scale,chirp]
  congr 1
  push_cast
  ring

#print axioms physical_zero
#print axioms Frame.axis_eq
end Flandrin.Graph
