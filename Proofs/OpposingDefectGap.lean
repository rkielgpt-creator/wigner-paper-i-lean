module
public import OpposingDefectModel

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

def lower (β a : ℝ) := a/(4*β)
def upper (β b : ℝ) := 128*b/β

def frame (β a b c d : ℝ) : Set Position :=
  (Icc (0:ℝ) 1 ×ˢ Icc c d ×ˢ Icc a b ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩
  {y : Position | |y.2.2.2.1|+y.2.2.2.2=1} ∩
  ({y : Position | y.2.2.2.1 ≤ lower β a*y.2.2.2.2} ∪
   {y : Position | upper β b*y.2.2.2.2 ≤ y.2.2.2.1})

theorem frame_compact (β a b c d : ℝ) : IsCompact (frame β a b c d) :=
  (((isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))).inter_right
      (isClosed_eq (by fun_prop) continuous_const)).inter_right
      ((isClosed_le (by fun_prop) (by fun_prop)).union (isClosed_le (by fun_prop) (by fun_prop))))

variable {β a b c d z : ℝ}

theorem slope_base (hb : 0 < β) (y : Position) (hz : z ∈ times) :
    slope β ((0,y),z) =
    y.2.2.2.1/4 - y.2.2.2.2 * (1/(β*z^2)*y.2.2.1) := by
  have hx : coord ((0,y),z) = ((0,0),z) := by simp [coord]
  have h : coord ((0,y),z) ∈ normalizedDomain β := hx ▸ normalizedDomain_base hb (times_pos hz)
  have hh := (dz_deriv (correction_smooth h)).deriv
  have hf : (fun t : ℝ => correction β ((0,y),t)) = fun _ => 0 := by
    funext t
    simp [correction]
  dsimp only at hh
  rw [hf,deriv_const'] at hh
  unfold slope
  rw [← hh,hx,(bandDz_base hb (times_pos hz)).2.1,zero_mul,zero_add]

theorem stationary_range (hb : 0 < β) (ha : 0 < a) {W : ℝ} (hw : W ∈ Icc a b)
    (hz : z ∈ times) :
    lower β a < 4*(1/(β*z^2)*W) ∧ 4*(1/(β*z^2)*W) < upper β b := by
  have hw₀ := ha.trans_le hw.1
  have hb₀ := hw₀.trans_le hw.2
  have hz₀ := times_pos hz
  have h₁ : z^2 ≤ 9 := by nlinarith [hz.2]
  have h₂ : 1/16 ≤ z^2 := by nlinarith [hz.1]
  unfold lower upper
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₁ ha.le,hw.1,ha]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hb₀.le,hw.2,hb₀]

theorem good_base (hb : 0 < β) (ha : 0 < a) {y : Position} (hy : y ∈ frame β a b c d)
    (hz : z ∈ times) : ((0,y),z) ∈ good β := by
  refine ⟨by simpa only [coord,Prod.fst_zero,Prod.snd_zero,mul_zero] using
    normalizedDomain_base hb (times_pos hz),?_⟩
  rw [slope_base hb y hz]
  intro hh
  have hj : |y.2.2.2.1|+y.2.2.2.2=1 := hy.1.2
  have hp : 0 < y.2.2.2.2 := by
    refine lt_of_le_of_ne hy.1.1.2.2.2.2.1 ?_
    intro ht
    rw [← ht,zero_mul,sub_zero] at hh
    rw [show y.2.2.2.1 = 0 by linarith only [hh],← ht,abs_zero] at hj
    norm_num at hj
  have he : y.2.2.2.1 = 4*(1/(β*z^2)*y.2.2.1)*y.2.2.2.2 := by linarith only [hh]
  obtain ⟨hl,hu⟩ := stationary_range hb ha hy.1.1.2.2.1 hz
  rcases hy.2 with hl'|hu'
  · exact (hl'.not_gt ((mul_lt_mul_of_pos_right hl hp).trans_eq he.symm))
  · exact (hu'.not_gt (he.trans_lt (mul_lt_mul_of_pos_right hu hp)))

#print axioms frame_compact
#print axioms slope_base
#print axioms stationary_range
#print axioms good_base

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
