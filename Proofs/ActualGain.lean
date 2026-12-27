module
public import PhysicalMoment
public import CarrierCap
public import BandTest

@[expose] public section
namespace Flandrin
open Real Complex MeasureTheory Finset
noncomputable section
def actualTest {d:ℕ}(k:ℕ)(B:ℝ)(ϵ:(Fin d→ℕ)→ℝ)(x:PhaseX d):ℝ:=
 bandTest k (roundEnergy x)/B*(cCarrier (Real.sqrt ((k:ℝ)/2)) k ϵ (phaseZ x)).re
def actualRadialWeight (k:ℕ)(B:ℝ)(t:ℝ):ℝ:=bandTest k t/B*shellD k*Real.exp (-t)
theorem actualTest_eq {d k:ℕ}(ϵ:(Fin d→ℕ)→ℝ)(B:ℝ)(x:PhaseX d):
 actualTest k B ϵ x=actualRadialWeight k B (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re :=by
 unfold actualTest actualRadialWeight;rw [physical_cCarrier];ring
theorem actualRadialWeight_cont (k:ℕ)(B:ℝ):Continuous (actualRadialWeight k B):=by
  unfold actualRadialWeight;exact (((bandTest_cont k).div_const B).mul continuous_const).mul (Real.continuous_exp.comp continuous_neg)
theorem actualTest_cap {d k:ℕ}(hk:0<k){B:ℝ}(hB:0<B)(ϵ:(Fin d→ℕ)→ℝ)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B)(x:PhaseX d):
 ‖actualTest k B ϵ x‖≤1 :=by
  have hp:0<(k:ℝ)/2:=by exact div_pos (Nat.cast_pos.mpr hk) (by norm_num)
  have hkr:(k:ℝ)=2*(Real.sqrt ((k:ℝ)/2))^2:=by rw [Real.sq_sqrt hp.le];ring
  have h0:=cCarrier_sphere_cap hk ϵ hB.le H (Real.sqrt_pos.mpr hp) hkr (phaseZ x)
  have hh:|bandTest k (roundEnergy x)|≤1:=by unfold bandTest;rw [abs_of_nonneg shellBump.nonneg];exact shellBump.le_one
  rw [actualTest,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hB]
  calc _≤(1/B)*B:=mul_le_mul (div_le_div_of_nonneg_right hh hB.le) ((Complex.abs_re_le_norm _).trans h0) (abs_nonneg _) (by positivity)
       _=1:=one_div_mul_cancel hB.ne'
theorem actualTest_moment {d:ℕ}(j:ℕ)(ϵ:(Fin d→ℕ)→ℝ)(he:∀i,ϵ i=1∨ϵ i= -1) {B:ℝ}(hB:0<B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell (4*j+2) ϵ w‖≤B) {U:ℝ}(hU:0≤U):
 (∫x in roundBall d U,actualTest (4*j+2) B ϵ x *
 (wignerPhase (mixedVacuum (signState (4*j+2) ϵ)) (mixedVacuum (signState (4*j+2) ϵ)) x).re ∂phaseVolume d) =
 (crossScale d (4*j+2)/shellD (4*j+2)/(2*B))*
 ∫x in roundBall d U,bandTest (4*j+2) (roundEnergy x)*scaledRadial (4*j+2) (roundEnergy x) ∂phaseVolume d :=by
  let k:=4*j+2
  have hk:0<k:=by dsimp [k];omega
  let h:=actualRadialWeight k B
  have hb(x:PhaseX d):‖h (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re‖≤1:=by
    rw [←actualTest_eq];exact actualTest_cap hk hB ϵ H x
  simp_rw [actualTest_eq]
  rw [signed_physical_moment j ϵ he h (actualRadialWeight_cont _ _) U hU hb]
  have heq(x:PhaseX d):h (roundEnergy x)*Real.exp (-(roundEnergy x))*(roundEnergy x)^k/2=
    (1/(shellD k*(2*B)))*(bandTest k (roundEnergy x)*scaledRadial k (roundEnergy x)) :=by
    dsimp only [h,actualRadialWeight]
    rw [←shellD_sq_gaussian hk,show Real.exp (-(2*roundEnergy x))=Real.exp (-(roundEnergy x))*Real.exp (-(roundEnergy x)) by rw [←Real.exp_add];congr 1;ring]
    field_simp [(shellD_pos hk).ne',hB.ne'] <;> ring
  change crossScale d k*(∫x in roundBall d U,h (roundEnergy x)*Real.exp (-(roundEnergy x))*(roundEnergy x)^k/2 ∂phaseVolume d)=_
  simp_rw [heq];rw [integral_const_mul];dsimp only [k];ring
#print axioms actualTest_moment
end
end Flandrin