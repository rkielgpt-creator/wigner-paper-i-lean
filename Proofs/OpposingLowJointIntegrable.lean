module
public import OpposingLowJointBound

@[expose] public section

/-! Absolute integrability before changing the order of integration.
Neither radial datum requires continuity or compact support. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data)
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open scoped Real ComplexConjugate
variable {M q T e d B : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

abbrev positiveVolume : Measure ℝ := volume.restrict (Ioi (0:ℝ))

def lowJointMeasure (m : ℝ × ℝ → ℂ) :=
  (volume.restrict (Function.support m)).prod (positiveVolume.prod positiveVolume)

theorem lowJoint_integrable (he : 0 < e) (hM : 1 ≤ M) (hq : 0 < q) (hq' : q ≤ 1)
    (hd : d ≤ 1) (hT : 0 < T) (hm : LowMask (paperB e) q d m)
    (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (s : ℝ) (ℓ : ℕ) (v f : Data ℝ) :
    Integrable (lowJoint e M q s T j χ m ℓ v f) (lowJointMeasure m) := by
  obtain ⟨B,hB,hb⟩ := lowWeight_bound hj hχ hs
  have hr := zero_lt_one.trans_le hM
  have h₁ := (tinyMajor_integral (H:=(2*T)^2*M) (by positivity) v).1
  have h₂ := (tinyMajor_integral (H:=(2*T)^2*(q*√M)^2) (by positivity) f).1
  have hi : IntegrableOn (fun _ => B*(q^2)⁻¹*Real.pi^2) (Function.support m) volume :=
    integrableOn_const ((measure_mono (hm.subset (paperB_pos e) hq hq' hd)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hu := Integrable.mul_prod hi ((h₁.integrableOn (s:=Ioi (0:ℝ))).mul_prod
    (h₂.integrableOn (s:=Ioi (0:ℝ))))
  refine hu.mono' (lowJoint_measurable he hr j hχ hm.measurable q s T ℓ v f).aestronglyMeasurable ?_
  rw [Measure.prod_restrict,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((measurableSet_support hm.measurable).prod
    (measurableSet_Ioi.prod measurableSet_Ioi))] with x hx
  exact lowJoint_le hr hq hT hm hB (hb M hM m hm.bound) s ℓ v f hx.1 hx.2.1 hx.2.2

end Wigner.Opposing.Tube
