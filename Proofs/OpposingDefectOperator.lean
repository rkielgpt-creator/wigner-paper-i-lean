module
public import OpposingDefectUniform
public import OpposingCompWindows

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

open Flandrin.OpposingShell
variable {β a b R C : ℝ} {p : Triple} {G : ℝ → ℝ → ℂ} {A : Operator ℝ}

theorem window_iff (u : ℝ) :
    u ∈ exterior β a b (dyadicParams R p) ↔
      4*R-u ∉ Icc (R*4^p.2.2*lower β a) (R*4^p.2.2*upper β b) := by
  have he : (dyadic p.2.2)^2 = 4^p.2.2 := by
    rw [dyadic,sq,← mul_zpow]
    norm_num
  simp only [exterior,mem_ofPred_eq,dyadicParams,he]

theorem output_error (h : Represents G A) (β a b R : ℝ) (p : Triple) :
    Represents (lost β a b (dyadicParams R p) G)
      (A - (posOp (Comparable.defect R (lower β a) (upper β b) p.2.2)).comp A) := by
  intro f
  let S := Comparable.defect R (lower β a) (upper β b) p.2.2
  change ∀ᵐ u : ℝ, (A f - S.action (A f)) u = _
  filter_upwards [Lp.coeFn_sub (A f) (S.action (A f)),S.ae_action (A f),h f] with u hu hs ha
  rw [hu,Pi.sub_apply,hs,ha]
  by_cases he : u ∈ exterior β a b (dyadicParams R p)
  · have hz := (window_iff u).mp he
    simp [S,Comparable.defect,energyWindow,hz,lost,energyAction,he]
  · have hz := not_not.mp (mt (window_iff u).mpr he)
    simp [S,Comparable.defect,energyWindow,hz,lost,energyAction,he]

theorem output_error_norm (h : Represents G A) (hC : 0 ≤ C)
    (hk : WholeBound (lost β a b (dyadicParams R p) G) C) :
    ‖A - (posOp (Comparable.defect R (lower β a) (upper β b) p.2.2)).comp A‖ ≤ C :=
  (output_error h β a b R p).norm_le hk hC

#print axioms window_iff
#print axioms output_error
#print axioms output_error_norm

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
