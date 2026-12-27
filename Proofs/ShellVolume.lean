module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Window
public import PhaseMeas
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace Flandrin
open Finset Real MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section
def roundEnergy {d:ℕ} (x:PhaseX d):ℝ:=quadraticWindow (fun _=>1) x
def roundBall (d:ℕ) (R:ℝ):Set (PhaseX d):=phaseCut (fun _=>1) R
def unitRoundMass (d:ℕ):ℝ:=(phaseVolume d).real (roundBall d 1)
theorem roundScale {d:ℕ} (r:ℝ) (x:PhaseX d):
 roundEnergy (r • x)=r^2*roundEnergy x := by
  unfold roundEnergy quadraticWindow
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  simp [Pi.smul_apply,smul_eq_mul];ring
theorem roundBall_scale (d:ℕ) (R:ℝ) (hR:0<R):
 roundBall d R=Real.sqrt R • roundBall d 1 := by
  let r:=Real.sqrt R
  have hr:0<r:=Real.sqrt_pos.mpr hR
  have hr2:r^2=R :=Real.sq_sqrt hR.le
  ext x;constructor
  · intro hx;refine ⟨r⁻¹ • x,?_,by change r • (r⁻¹ • x)=_;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]⟩
    change roundEnergy (r⁻¹ • x)≤1
    change roundEnergy x≤R at hx
    rw [roundScale,inv_pow,hr2,←div_eq_inv_mul,div_le_iff₀ hR];simpa using hx
  · rintro ⟨y,hy,rfl⟩
    change roundEnergy (r • y)≤R
    change roundEnergy y≤1 at hy
    rw [roundScale,hr2];nlinarith [mul_le_mul_of_nonneg_left hy hR.le]
theorem roundBall_mass (d:ℕ) (R:ℝ) (hR:0<R):
 (phaseVolume d).real (roundBall d R)=R^d*unitRoundMass d := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  change (volume:Measure (PhaseX d)).real _=R^d*(volume:Measure (PhaseX d)).real _
  rw [roundBall_scale d R hR,Measure.real,Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg R),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  change (Real.sqrt R)^Module.finrank ℝ (PhaseX d)*_=_
  have hd:Module.finrank ℝ (PhaseX d)=2*d:=by
    simp [Module.finrank_pi_fintype,Module.finrank_prod,mul_comm]
  rw [hd,pow_mul,Real.sq_sqrt hR.le];rfl
theorem unitRoundMass_pos (d:ℕ):0<unitRoundMass d := by
  let O:Set (PhaseX d):={x|roundEnergy x<1}
  have ho:IsOpen O:=isOpen_lt (show Continuous (@roundEnergy d) by unfold roundEnergy quadraticWindow;fun_prop) continuous_const
  have hn:O.Nonempty := ⟨0,by simp [O,roundEnergy,quadraticWindow]⟩
  have hsub:O⊆ roundBall d 1:=by
    intro x hx;change roundEnergy x<1 at hx;change roundEnergy x≤1;exact hx.le
  have hpos:0<(volume:Measure (PhaseX d)) (roundBall d 1):=(ho.measure_pos volume hn).trans_le (measure_mono hsub)
  have hfin:(volume:Measure (PhaseX d)) (roundBall d 1)<⊤:= (phaseCut_compact _ (fun _=>zero_lt_one) 1 zero_le_one).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hfin.ne
#print axioms roundBall_mass
#print axioms unitRoundMass_pos
end
end Flandrin