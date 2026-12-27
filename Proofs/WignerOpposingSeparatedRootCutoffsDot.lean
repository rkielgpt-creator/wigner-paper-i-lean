module
public import WignerOpposingSeparatedCompactChartDot

@[expose] public section

/-! Explicit fixed signed-root shell and unequal-ratio cutoffs.
These are legitimate choices of the manuscript's smooth cutoffs,
including neighborhoods of the axes and strictly interior support
in a fixed enlarged rectangle. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set
open scoped ContDiff

def separatedLeftRatioCutoffDot (ρ ε X Y : ℝ) : ℝ :=
  smoothTransition ((ρ^2*X^2-Y^2)/ε)

def separatedRightRatioCutoffDot (ρ ε X Y : ℝ) : ℝ :=
  separatedLeftRatioCutoffDot ρ ε Y X

def separatedEnergyShellDot (E₀ E₁ C₁ C₀ X Y : ℝ) : ℝ :=
  smoothTransition ((X^2+Y^2-E₀)/(E₁-E₀))*
    smoothTransition ((C₀-X^2-Y^2)/(C₀-C₁))

set_option maxHeartbeats 1000000 in
theorem separatedRatioCutoff_smooth_dot (ρ ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => separatedLeftRatioCutoffDot ρ ε p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => separatedRightRatioCutoffDot ρ ε p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ×ℝ => (ρ^2*p.1^2-p.2^2)/ε) := by fun_prop
  have hleft : ContDiff ℝ ∞ (fun p : ℝ×ℝ => separatedLeftRatioCutoffDot ρ ε p.1 p.2) := by
    unfold separatedLeftRatioCutoffDot
    exact smoothTransition.contDiff.comp h
  have hswap : ContDiff ℝ ∞ (fun p : ℝ×ℝ => (p.2,p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  refine ⟨hleft,?_⟩
  unfold separatedRightRatioCutoffDot
  exact hleft.comp hswap

theorem separatedLeftRatio_guard_dot {ρ ε X Y : ℝ} (hρ : 0≤ρ) (hε : 0<ε)
    (hχ : separatedLeftRatioCutoffDot ρ ε X Y≠0) :
    |Y| ≤ ρ*|X| := by
  have hnum : 0 < (ρ^2*X^2-Y^2)/ε := by
    by_contra h
    apply hχ
    exact smoothTransition.zero_of_nonpos (le_of_not_gt h)
  have hsq : Y^2 ≤ ρ^2*X^2 := by
    have hh := (div_pos_iff.mp hnum).resolve_right (fun h => not_lt_of_ge hε.le h.2)
    linarith only [hh.1]
  by_contra h
  have h' := lt_of_not_ge h
  have hprod := mul_pos (sub_pos.mpr h') (show 0 < |Y| + ρ*|X| by
    have := abs_nonneg Y; have := mul_nonneg hρ (abs_nonneg X); linarith)
  have H : (|Y| - ρ*|X|)*(|Y| + ρ*|X|)=Y^2-ρ^2*X^2 := by
    calc
      _=|Y| ^ 2-ρ^2*|X| ^ 2 := by ring
      _=_ := by rw [sq_abs,sq_abs]
  linarith only [hprod,H,hsq]

theorem separatedLeftRatio_one_dot {ρ ρ₀ ε X Y E : ℝ}
    (hρ₀ : 0≤ρ₀) (hρ : ρ₀≤ρ) (hε : 0<ε)
    (hE : E≤X^2+Y^2) (hRatio : |Y|≤ρ₀*|X|)
    (hεE : ε≤(ρ^2-ρ₀^2)*E/(1+ρ₀^2)) :
    separatedLeftRatioCutoffDot ρ ε X Y=1 := by
  have hsY : Y^2 ≤ ρ₀^2*X^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg Y) hRatio 2
    rwa [sq_abs,mul_pow,sq_abs] at h
  have hsX : E/(1+ρ₀^2)≤X^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hE,hsY]
  have hρsq : 0≤ρ^2-ρ₀^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hρ₀ hρ 2)
  have hP := mul_le_mul_of_nonneg_left hsX hρsq
  unfold separatedLeftRatioCutoffDot
  apply smoothTransition.one_of_one_le
  apply (le_div_iff₀ hε).mpr
  rw [one_mul]
  have heq : (ρ^2-ρ₀^2)*(E/(1+ρ₀^2)) =
      (ρ^2-ρ₀^2)*E/(1+ρ₀^2) := by ring
  rw [heq] at hP
  nlinarith only [hP,hεE,hsY]

theorem separatedRatio_disjoint_dot {ρ ε X Y : ℝ} (hρ : 0≤ρ) (hρ' : ρ<1) (hε : 0<ε) :
    separatedLeftRatioCutoffDot ρ ε X Y=0 ∨ separatedRightRatioCutoffDot ρ ε X Y=0 := by
  by_contra h
  push Not at h
  have hl := separatedLeftRatio_guard_dot hρ hε h.1
  have hr := separatedLeftRatio_guard_dot hρ hε h.2
  have h2 : |X|≤ρ^2*|X| := by nlinarith only [hr,mul_le_mul_of_nonneg_left hl hρ]
  have hstrict : ρ^2<1 := by nlinarith [mul_pos (sub_pos.mpr hρ') (show 0<1+ρ by positivity)]
  have hx : 0 < |X| := by
    by_contra h0
    have hx0 : X=0 := abs_eq_zero.mp (le_antisymm (le_of_not_gt h0) (abs_nonneg _))
    have hy0 : Y=0 := by
      rw [hx0,abs_zero,mul_zero] at hl
      exact abs_eq_zero.mp (le_antisymm hl (abs_nonneg _))
    apply h.1
    simp [separatedLeftRatioCutoffDot,hx0,hy0,smoothTransition.zero_of_nonpos]
  nlinarith only [h2,mul_pos (sub_pos.mpr hstrict) hx]

theorem separatedEnergyShell_smooth_dot (E₀ E₁ C₁ C₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => separatedEnergyShellDot E₀ E₁ C₁ C₀ p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ×ℝ => (p.1^2+p.2^2-E₀)/(E₁-E₀)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ×ℝ => (C₀-p.1^2-p.2^2)/(C₀-C₁)) := by fun_prop
  exact (smoothTransition.contDiff.comp h1).mul (smoothTransition.contDiff.comp h2)

theorem separatedEnergyShell_guard_dot {E₀ E₁ C₁ C₀ X Y : ℝ}
    (hE : E₀<E₁) (hC : C₁<C₀)
    (hχ : separatedEnergyShellDot E₀ E₁ C₁ C₀ X Y≠0) :
    E₀≤X^2+Y^2 ∧ X^2+Y^2≤C₀ := by
  unfold separatedEnergyShellDot at hχ
  have h1 : 0 < (X^2+Y^2-E₀)/(E₁-E₀) := by
    by_contra h
    apply hχ
    rw [smoothTransition.zero_of_nonpos (le_of_not_gt h),zero_mul]
  have h2 : 0 < (C₀-X^2-Y^2)/(C₀-C₁) := by
    by_contra h
    apply hχ
    rw [smoothTransition.zero_of_nonpos (le_of_not_gt h),mul_zero]
  have hp1 := (div_pos_iff.mp h1).resolve_right (fun h => not_lt_of_ge (sub_nonneg.mpr hE.le) h.2)
  have hp2 := (div_pos_iff.mp h2).resolve_right (fun h => not_lt_of_ge (sub_nonneg.mpr hC.le) h.2)
  exact ⟨by linarith only [hp1.1],by linarith only [hp2.1]⟩

theorem separatedEnergyShell_one_dot {E₀ E₁ C₁ C₀ X Y : ℝ}
    (hE : E₀<E₁) (hC : C₁<C₀)
    (hL : E₁≤X^2+Y^2) (hR : X^2+Y^2≤C₁) :
    separatedEnergyShellDot E₀ E₁ C₁ C₀ X Y=1 := by
  unfold separatedEnergyShellDot
  rw [smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hE)).mpr (by linarith)),
    smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hC)).mpr (by linarith))]
  norm_num

/-- The small-ratio branch cutoffs can be used on a signed-root
rectangle of fixed width independent of all frequencies. -/
theorem separatedEnergyShell_rectangle_faces_dot {E₀ E₁ C₁ C₀ L : ℝ}
    (hE : E₀<E₁) (hC : C₁<C₀) (hL : C₀<L^2) (X Y : ℝ) :
    separatedEnergyShellDot E₀ E₁ C₁ C₀ (-L) Y=0 ∧
    separatedEnergyShellDot E₀ E₁ C₁ C₀ L Y=0 ∧
    separatedEnergyShellDot E₀ E₁ C₁ C₀ X (-L)=0 ∧
    separatedEnergyShellDot E₀ E₁ C₁ C₀ X L=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra h <;>
    have hh := (separatedEnergyShell_guard_dot hE hC h).2 <;>
    nlinarith only [hh,hL,sq_nonneg X,sq_nonneg Y]

/-- The complementary both-large-energy region has both physical
energies bounded below after removing the two smooth ratio cutoffs. -/
theorem separatedRatio_complement_lower_dot {ρ ρ₀ ε X Y E : ℝ}
    (hρ₀ : 0<ρ₀) (hρ : ρ₀≤ρ) (hρ' : ρ<1) (hε : 0<ε)
    (_hE : 0<E) (hXY : E≤X^2+Y^2)
    (hεE : ε≤(ρ^2-ρ₀^2)*E/(1+ρ₀^2))
    (hRem : 1-separatedLeftRatioCutoffDot ρ ε X Y-
      separatedRightRatioCutoffDot ρ ε X Y ≠ 0) :
    E*ρ₀^2/(1+ρ₀^2)≤X^2 ∧ E*ρ₀^2/(1+ρ₀^2)≤Y^2 := by
  have hρ0 : 0≤ρ := hρ₀.le.trans hρ
  have hd := separatedRatio_disjoint_dot (X:=X) (Y:=Y) hρ0 hρ' hε
  have hX : ρ₀*|Y| < |X| := by
    by_contra hh
    have hYX : E ≤ Y^2+X^2 := by linarith only [hXY]
    have h1 := separatedLeftRatio_one_dot hρ₀.le hρ hε hYX (le_of_not_gt hh) hεE
    have h0 : separatedLeftRatioCutoffDot ρ ε X Y=0 := by
      rcases hd with h|h
      · exact h
      · rw [separatedRightRatioCutoffDot] at h
        rw [h1] at h
        norm_num at h
    rw [separatedRightRatioCutoffDot,h1,h0] at hRem
    norm_num at hRem
  have hY : ρ₀*|X| < |Y| := by
    by_contra hh
    have h1 := separatedLeftRatio_one_dot hρ₀.le hρ hε hXY (le_of_not_gt hh) hεE
    have h0 : separatedRightRatioCutoffDot ρ ε X Y=0 := by
      rcases hd with h|h
      · rw [h1] at h
        norm_num at h
      · exact h
    rw [h1,h0] at hRem
    norm_num at hRem
  have hsX := pow_le_pow_left₀ (mul_nonneg hρ₀.le (abs_nonneg Y)) hX.le 2
  have hsY := pow_le_pow_left₀ (mul_nonneg hρ₀.le (abs_nonneg X)) hY.le 2
  rw [mul_pow,sq_abs,sq_abs] at hsX hsY
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsX,mul_le_mul_of_nonneg_right hXY (sq_nonneg ρ₀)]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hsY,mul_le_mul_of_nonneg_right hXY (sq_nonneg ρ₀)]

#print axioms separatedRatioCutoff_smooth_dot
#print axioms separatedLeftRatio_guard_dot
#print axioms separatedLeftRatio_one_dot
#print axioms separatedRatio_disjoint_dot
#print axioms separatedEnergyShell_smooth_dot
#print axioms separatedEnergyShell_guard_dot
#print axioms separatedEnergyShell_one_dot
#print axioms separatedEnergyShell_rectangle_faces_dot
#print axioms separatedRatio_complement_lower_dot

end Wigner.Opposing.Tube
