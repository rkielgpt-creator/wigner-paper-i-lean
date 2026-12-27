module
public import PhysicalTwoShear
public import TwoShearMean
public import WidthDivergence
public import NormalizeMass
public import ResponseMass
public import ThresholdWitness

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset ProbabilityTheory
noncomputable section
/-- For any fixed positive shear, the intersections of the two opposite symplectic
    images of the same ball have unbounded positive physical Wigner mass in every fixed d≥5. -/
theorem fixed_two_shear_unbounded (d:ℕ) (hd:5≤d) {e:ℝ} (he:0<e) (M:ℝ) :
 ∃ R:ℝ, 0<R ∧ ∃G:PhysicalH d, ‖G‖=1 ∧
 M<(∫x in shearCut (1+e^2/4) e R, wignerPhase G G x ∂phaseVolume d).re := by
  let b:ℝ:=1+e^2/4
  have hb:0<b:=by dsimp [b];positivity
  let C:ℝ:=2*e/(e^2+9)/Real.pi
  have hC:0<C:=by dsimp [C];positivity
  have hg:0<peakGain b:=by unfold peakGain;positivity
  let m:=max M 0
  have hm:0≤m:=le_max_right _ _
  let T:=m*(4*Real.sqrt Real.pi)^d
  have hT:0≤T:=by dsimp [T];positivity
  obtain ⟨r,hr1,hbig⟩:=divergent_width hd hC hg T
  have hr:0<r:=lt_of_lt_of_le zero_lt_one hr1
  have hD:=widthD_ge hr1
  have hk:=width_positive hr
  have hs:=inv_pos.mpr (widthD_pos hr)
  have hmass:=response_mass_lower d he hb hr hD
  have heq:=twoShearMean_re d hb he hs _ _ hk.1 hk.2
  have higher:T<(∫R,twoShearMeanF d b e (widthK r) (widthA r) R ∂expMeasure ((widthD r)⁻¹)).re := by
    rw [heq]
    exact hbig.trans_le hmass
  obtain ⟨R,hR,hRmass⟩:=positive_threshold_from_mean hs hT _ higher
  have hh: (∫x in shearCut b e R, wignerPhase (doubleLp d r hr) (doubleLp d r hr) x ∂phaseVolume d)=twoShearMeanF d b e (widthK r) (widthA r) R := by
    unfold twoShearMeanF
    apply integral_congr_ae
    exact ae_of_all _ (doubleLp_phase r hr)
  have hw:m*‖doubleLp d r hr‖^2<(∫x in shearCut b e R, wignerPhase (doubleLp d r hr) (doubleLp d r hr) x ∂phaseVolume d).re := by
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (doubleLp_sq d r hr) hm).trans_lt hRmass
  obtain ⟨G,hG,hg'⟩:=normalize_wigner_large ((phaseVolume d).restrict (shearCut b e R)) (doubleLp d r hr) hm hw
  exact ⟨R,hR,G,hG,(le_max_left M 0).trans_lt hg'⟩
#print axioms fixed_two_shear_unbounded
end
end Flandrin