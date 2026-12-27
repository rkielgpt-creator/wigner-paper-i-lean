module
public import PaperOneTrapassoOverlap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Literal short-cell cutoff and phase-error geometry

This is the L²-only localization of the short part of the actual physical
kernel (Trapasso arXiv:2612.40076v1, §4). The retained mathematical inputs
are the 16-comparability of intersecting doubles and the actual midpoint
curvature error, in physical momentum f=2πγ. The latter is a separate
geometric proof obligation. No maximal-transform or operator bound
is assumed here.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Complex Set
attribute [local instance] Classical.propDecidable

/-- Actual midpoint support: near offsets from a given midpoint cell
put both time variables inside its double. -/
theorem short_midpoint_double_support_dot {a b x y : ℝ}
    (hm : (x+y)/2∈Ico a b) (hNear : |x-y|<b-a) :
    x∈cellDoubleDot a b ∧ y∈cellDoubleDot a b := by
  have ht := abs_lt.mp hNear
  change (a-(b-a)/2≤x ∧ x≤b+(b-a)/2) ∧
    (a-(b-a)/2≤y ∧ y≤b+(b-a)/2)
  exact ⟨⟨by linarith [hm.1,ht.1],by linarith [hm.2,ht.2]⟩,
    ⟨by linarith [hm.1,ht.2],by linarith [hm.2,ht.1]⟩⟩

/-- A small output-cell band puts the actual midpoint and the input y
inside the same doubled output cell. -/
theorem short_output_double_support_dot {a b x y : ℝ}
    (hx : x∈Ico a b) (hpos : a<b) (hs : |x-y|<(b-a)/32) :
    (x+y)/2∈cellDoubleDot a b ∧ y∈cellDoubleDot a b := by
  have ht := abs_lt.mp hs
  change (a-(b-a)/2≤(x+y)/2 ∧ (x+y)/2≤b+(b-a)/2) ∧
    (a-(b-a)/2≤y ∧ y≤b+(b-a)/2)
  exact ⟨⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩,
    ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩⟩

/-- The small band lies inside the genuine near-midpoint cutoff.
The ratio implication is an exact consequence of the separately proved
stopping geometry, not an axiom about the graph. -/
theorem short_small_band_subset_dot {a b c d x y : ℝ}
    (hab : a<b) (hx : x∈Ico a b) (hm : (x+y)/2∈Ico c d)
    (hcd : c<d)
    (hRatio : ∀ z∈cellDoubleDot a b, z∈cellDoubleDot c d → b-a≤16*(d-c))
    (hs : |x-y|<(b-a)/32) : |x-y|<d-c := by
  have hD := short_output_double_support_dot hx hab hs
  have hmD := cell_subset_double_dot hcd hm
  have h := hRatio _ hD.1 hmD
  linarith

/-- The cutoff discrepancy has a quantitative positive lower separation. -/
theorem short_difference_separation_dot {a b c d x y : ℝ}
    (hab : a<b) (hx : x∈Ico a b) (hm : (x+y)/2∈Ico c d)
    (hRatio : ∀ z∈cellDoubleDot c d, z∈cellDoubleDot a b → d-c≤16*(b-a))
    (hNear : |x-y|<d-c) (hNot : ¬ |x-y|<(b-a)/32) :
    (d-c)/512≤|x-y| := by
  have hD := short_midpoint_double_support_dot hm hNear
  have hxD := cell_subset_double_dot hab hx
  have h := hRatio _ hD.1 hxD
  linarith [le_of_not_gt hNot]

/-- Physical factor without its separation cutoffs. -/
def shortPlainValueDot (t : ℝ) : ℂ :=
  1/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))

def shortGaugedValueDot (δ t : ℝ) : ℂ :=
  Complex.exp (((-δ:ℝ):ℂ)*Complex.I)/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))

theorem short_denominator_norm_dot (t : ℝ) :
    ‖2*(Real.pi:ℂ)*Complex.I*(t:ℂ)‖=2*Real.pi*|t| := by
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

/-- On the near band, the literal midpoint phase error costs ≤1/(8s).
The hypothesis is the physical version of the curvature midpoint bound
together with s²μ(3I)≤1. -/
theorem short_phase_erasure_dot {δ t s : ℝ} (hs : 0<s) (ht : t≠0)
    (hNear : |t|<s) (hδ : |δ|≤2*Real.pi*|t|^2/(8*s^2)) :
    ‖shortGaugedValueDot δ t-shortPlainValueDot t‖≤1/(8*s) := by
  have ht0 : 0 < |t| := abs_pos.mpr ht
  have hExp : ‖Complex.exp (((-δ:ℝ):ℂ)*Complex.I)-(1:ℂ)‖≤|δ| := by
    simpa only [mul_comm,Real.norm_eq_abs,abs_neg] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(-δ)))
  unfold shortGaugedValueDot shortPlainValueDot
  rw [← sub_div,norm_div,short_denominator_norm_dot]
  calc
    _ ≤ |δ|/(2*Real.pi*|t|) :=
      div_le_div_of_nonneg_right hExp (by positivity)
    _ ≤ (2*Real.pi*|t|^2/(8*s^2))/(2*Real.pi*|t|) :=
      div_le_div_of_nonneg_right hδ (by positivity)
    _ = |t|/(8*s^2) := by
      field_simp [Real.pi_ne_zero,abs_ne_zero.mpr ht,hs.ne']
    _ ≤ s/(8*s^2) := div_le_div_of_nonneg_right hNear.le (by positivity)
    _ = 1/(8*s) := by field_simp [hs.ne']

/-- On the actual band discrepancy, unit phase and positive separation
give an elementary uniform bound, independent of curvature. -/
theorem short_discrepancy_value_dot {δ t s : ℝ} (hs : 0<s)
    (hsep : s/512≤|t|) : ‖shortGaugedValueDot δ t‖ ≤ 256/s := by
  have hLower : s/256 ≤ 2*Real.pi*|t| := by
    calc
      _ ≤ 2*|t| := by linarith
      _ ≤ 2*Real.pi*|t| := by
        have hπ : (1:ℝ)≤Real.pi := by
          have h := Real.sin_le (show 0≤Real.pi/2 by positivity)
          rw [Real.sin_pi_div_two] at h
          linarith
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
  unfold shortGaugedValueDot
  rw [norm_div,Complex.norm_exp_ofReal_mul_I,short_denominator_norm_dot]
  calc
    _ ≤ 1/(s/256) := div_le_div_of_nonneg_left zero_le_one (by positivity) hLower
    _ = _ := by field_simp [hs.ne']

/-- Full pointwise short-kernel error in the physical convention. Its
support and bound refer to the actual midpoint cell, not a selected
output cutoff independent of the physical variables. -/
theorem short_pointwise_error_dot {a b c d x y ε δ : ℝ}
    (hab : a<b) (hcd : c<d) (hε : 0<ε)
    (hx : x∈Ico a b) (hm : (x+y)/2∈Ico c d)
    (hRatio₁ : ∀ z∈cellDoubleDot a b, z∈cellDoubleDot c d → b-a≤16*(d-c))
    (hRatio₂ : ∀ z∈cellDoubleDot c d, z∈cellDoubleDot a b → d-c≤16*(b-a))
    (hδ : |x-y|<d-c → |δ|≤2*Real.pi*|x-y|^2/(8*(d-c)^2)) :
    ‖(if ε < |x-y| ∧ |x-y|<d-c then shortGaugedValueDot δ (x-y) else 0) -
      (if ε < |x-y| ∧ |x-y|<(b-a)/32 then shortPlainValueDot (x-y) else 0)‖ ≤
      (if x∈cellDoubleDot c d ∧ y∈cellDoubleDot c d then 300/(d-c) else 0) := by
  have hs : 0<d-c := sub_pos.mpr hcd
  by_cases hn : ε < |x-y| ∧ |x-y|<d-c
  · have hD := short_midpoint_double_support_dot hm hn.2
    have ht : x-y≠0 := abs_pos.mp (hε.trans hn.1)
    rw [ite_eq_left hn,ite_eq_left hD]
    by_cases hb : ε < |x-y| ∧ |x-y|<(b-a)/32
    · rw [ite_eq_left hb]
      refine (short_phase_erasure_dot hs ht hn.2 (hδ hn.2)).trans ?_
      calc
        1/(8*(d-c)) ≤ 1/(d-c) :=
          div_le_div_of_nonneg_left zero_le_one hs (by linarith)
        _ ≤ 300/(d-c) := div_le_div_of_nonneg_right (by norm_num) hs.le
    · rw [ite_eq_right hb,sub_zero]
      have hNot : ¬ |x-y|<(b-a)/32 := fun h => hb ⟨hn.1,h⟩
      have ht' := short_difference_separation_dot hab hx hm hRatio₂ hn.2 hNot
      exact (short_discrepancy_value_dot hs ht').trans
        (div_le_div_of_nonneg_right (by norm_num) hs.le)
  · have hb : ¬ (ε < |x-y| ∧ |x-y|<(b-a)/32) := fun h =>
        hn ⟨h.1,short_small_band_subset_dot hab hx hm hcd hRatio₁ h.2⟩
    rw [ite_eq_right hn,ite_eq_right hb,sub_self,norm_zero]
    split_ifs <;> positivity

#print axioms short_midpoint_double_support_dot
#print axioms short_output_double_support_dot
#print axioms short_small_band_subset_dot
#print axioms short_difference_separation_dot
#print axioms short_denominator_norm_dot
#print axioms short_phase_erasure_dot
#print axioms short_discrepancy_value_dot
#print axioms short_pointwise_error_dot
end Wigner.PaperOneTrapasso
