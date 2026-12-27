module
public import AngularIdentity
public import PhysicalProfile
public import PhysicalCancellation

@[expose] public section
namespace Flandrin
open Real Complex Finset MeasureTheory
noncomputable section
/-- Signed mixed-state Wigner moment on a real phase ball. Full operator Wigner,
not merely a model radial integral. The left has both self terms, which vanish
only after symmetry and integration. -/
theorem signed_physical_moment {d:ℕ} (j:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (he:∀i,ϵ i=1 ∨ ϵ i= -1)
 (h:ℝ→ℝ) (hc:Continuous h) (U:ℝ) (hU:0≤U) {C:ℝ}
 (hb:∀x:PhaseX d,‖h (roundEnergy x)*(signedShell (4*j+2) ϵ (phaseZ x)).re‖≤C):
 (∫x in roundBall d U,(h (roundEnergy x)*(signedShell (4*j+2) ϵ (phaseZ x)).re)*
 (wignerPhase (mixedVacuum (signState (4*j+2) ϵ)) (mixedVacuum (signState (4*j+2) ϵ)) x).re ∂phaseVolume d)=
 crossScale d (4*j+2)*(∫x in roundBall d U,h (roundEnergy x)*Real.exp (-(roundEnergy x))*roundEnergy x^(4*j+2)/2 ∂phaseVolume d) :=by
  let k:=4*j+2
  let H:PhaseX d→ℝ:=fun x=>h (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re
  have hR:Continuous (@roundEnergy d):=by unfold roundEnergy quadraticWindow;fun_prop
  have hH:Continuous H:=(hc.comp hR).mul (Complex.continuous_re.comp (signed_phase_cont ϵ))
  have iso:=isolate_vacuum_shell (k:=k) (normalizedSigns k ϵ) hU H hH.measurable hb (profile_odd j ϵ h)
  change (∫x in roundBall d U,H x*(wignerPhase (mixedVacuum (signState k ϵ)) (mixedVacuum (signState k ϵ)) x).re ∂phaseVolume d)=_
  refine iso.trans ?_
  change (∫x in roundBall d U,H x*(wignerPhase (signState k ϵ) (physicalHermite (0:Fin d→ℕ)) x).re ∂phaseVolume d)=_
  let a:ℝ→ℝ:=fun t=>h t*Real.exp (-t)
  have ha:Continuous a:=hc.mul (Real.continuous_exp.comp continuous_neg)
  have heq(x:PhaseX d):H x*(wignerPhase (signState k ϵ) (physicalHermite (0:Fin d→ℕ)) x).re=
    crossScale d k*(a (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re^2) :=by
    rw [sign_cross_real];dsimp [H,a];ring
  simp_rw [heq]
  rw [integral_const_mul,radial_angular_integral (show 0<k by dsimp [k];omega) ϵ he a ha U hU]
#print axioms signed_physical_moment
end
end Flandrin