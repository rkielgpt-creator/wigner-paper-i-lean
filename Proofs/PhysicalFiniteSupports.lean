module
public import HermiteRegion
public import HermiteShellSpace
public import FiniteClosedCutWitness
public import PhysicalEllipsoidCommutation
public import Window

@[expose] public section
namespace Flandrin
open MeasureTheory Set Complex Finset
open scoped ENNReal BigOperators
noncomputable section
theorem hermite_phase_integrable {d:ℕ}(k:Fin d→ℕ):
 Integrable (wignerPhase (physicalHermite k) (physicalHermite k)) (phaseVolume d):=by
 have H:=mode_integrable k (fun _=>1) (fun _=>zero_lt_one)
 have hM:Integrable (modeWeight k 1) (Measure.map energies (phaseVolume d)):=by
  rw [map_energies];exact H.smul_measure (by finiteness)
 have hm:Measurable (@energies d):=by unfold energies energyOne;fun_prop
 have hi:=hM.comp_measurable hm
 simp_rw [funext (hermite_wigner_phase k)]
 exact hi.ofReal.const_mul _
/-- Signed radial Hermite mass, on physical phase space rather than on a
formal diagonal substitute. -/
theorem hermite_region_real {d:ℕ}(k:Fin d→ℕ)(D:Set (Fin d→ℝ))(hm:MeasurableSet D):
 (∫x in energies ⁻¹' D,(wignerPhase (physicalHermite k) (physicalHermite k) x).re ∂phaseVolume d)=
 ∫y in D,modeWeight k 1 y ∂radiiAxis d:=by
 calc
  _=(∫x in energies ⁻¹' D,wignerPhase (physicalHermite k) (physicalHermite k) x ∂phaseVolume d).re:=integral_re (hermite_phase_integrable k).integrableOn
  _= _:=by rw [hermite_region_measure k D hm,_root_.integral_complex_ofReal,Complex.ofReal_re]
/-- If the squared-energy region of strict Hermite excess is an intersection
of closed centered diagonal ellipsoid cuts, a finite actual family already
has the excess. Orthant tangents are sufficient, since energies are positive. -/
theorem hermite_finite_supports {d:ℕ}{ι:Type*}[Nonempty ι](k:Fin (d+1)→ℕ)(D:Set (Fin (d+1)→ℝ))
 (hm:MeasurableSet D)(a:ι→Fin (d+1)→ℝ)(R L:ℝ)
 (hc:∀i,(energies ⁻¹' D:Set (PhaseX (d+1)))⊆phaseCut (a i) R)
 (hs:∀x:PhaseX (d+1),energies x∉D→∃i,x∉phaseCut (a i) R)
 (hl:L<∫y in D,modeWeight k 1 y ∂radiiAxis (d+1)):
 ∃S:Finset ι,L<∫x in ⋂i∈S,phaseCut (a i) R,(wignerPhase (physicalHermite k) (physicalHermite k) x).re ∂phaseVolume (d+1):=by
 apply finite_closed_cut_witness (phaseVolume (d+1)) _ (hermite_phase_integrable k).re (energies ⁻¹' D) (fun i=>phaseCut (a i) R) (fun i=>phaseCut_closed _ _) hc hs L
 exact hl.trans_eq (hermite_region_real k D hm).symm
#print axioms hermite_phase_integrable
#print axioms hermite_finite_supports
end
end Flandrin