module
public import Ellipsoid
public import PhysicalPair

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
/-- The compressed operator with the proved sharp norm has exactly the
physical cutoff-Wigner matrix elements on the coherent-state dictionary. -/
theorem operator_packet_cut {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R)
    (z w:Fin (d+1)→ℂ) : ⟪packetLp w,ellipsoidDiag a ha R hR (packetLp z)⟫=
      packetCut (fun i=>(a i)⁻¹) z w R := by
  let D:=diagOperator (modesAt a R) (vacuumMass a R) (vacuum_nonneg a ha R hR) (fun k=>mode_vacuum_dominates k a ha R hR)
  let T:=bargmann (d+1)
  change ⟪packetLp w,ContinuousLinearMap.adjoint T.toContinuousLinearMap (D (T (packetLp z)))⟫=_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪bargmann (d+1) (packetLp w),D (bargmann (d+1) (packetLp z))⟫=_
  rw [bargmann_packet,bargmann_packet,physical_packet_series a ha z w R hR]
  rw [lp.inner_eq_tsum,superMode,←tsum_mul_left]
  apply tsum_congr; intro k
  let h:ℂ:=Real.sqrt (gramMass (d+1))
  change ((modeCDF k a R:ℂ) * (h*gammaCoeff z k))*conj (h*gammaCoeff w k)=_
  rw [map_mul,←gamma_cross z w k]
  have hh : h*conj h=(Real.sqrt Real.pi:ℂ)^(d+1) := by
    unfold h; rw [Complex.conj_ofReal,←sq]
    exact_mod_cast Real.sq_sqrt (gramMass_pos (d+1)).le
  rw [←hh]; ring
#print axioms operator_packet_cut
end
end Flandrin
