module
public import OpposingUnequalPhysicalCutoff

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real
open scoped ContDiff

/-- Smooth formulas on the whole energy plane. These use U and V
directly, avoiding singular square roots on either coordinate axis. -/
def retainedEnergyShell (E₀ E₁ C₁ C₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  smoothTransition ((p.1+p.2-E₀)/(E₁-E₀)) *
    smoothTransition ((C₀-p.1-p.2)/(C₀-C₁))

def retainedEnergyRatio (ρ ε U V : ℝ) : ℝ :=
  smoothTransition ((ρ^2*U-V)/ε)

def retainedEnergyMiddle (E₀ E₁ C₁ C₀ ρ ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedEnergyShell E₀ E₁ C₁ C₀ p *
    (1-retainedEnergyRatio ρ ε p.1 p.2-retainedEnergyRatio ρ ε p.2 p.1)

def retainedEnergyFloor (E₀ ρ₀ : ℝ) : ℝ := E₀*ρ₀^2/(1+ρ₀^2)

theorem retainedEnergy_smooth (E₀ E₁ C₁ C₀ ρ ε : ℝ) :
    ContDiff ℝ ∞ (retainedEnergyShell E₀ E₁ C₁ C₀) ∧
    ContDiff ℝ ∞ (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1+p.2-E₀)/(E₁-E₀)) := by fun_prop
  have hB : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (C₀-p.1-p.2)/(C₀-C₁)) := by fun_prop
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (ρ^2*p.1-p.2)/ε) := by fun_prop
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (ρ^2*p.2-p.1)/ε) := by fun_prop
  have hS : ContDiff ℝ ∞ (retainedEnergyShell E₀ E₁ C₁ C₀) :=
    (smoothTransition.contDiff.comp hA).mul (smoothTransition.contDiff.comp hB)
  exact ⟨hS,hS.mul ((contDiff_const.sub (smoothTransition.contDiff.comp hL)).sub
    (smoothTransition.contDiff.comp hR))⟩

theorem retainedEnergy_shell_guard {E₀ E₁ C₁ C₀ : ℝ} (hE : E₀ < E₁) (hC : C₁ < C₀)
    {p : ℝ × ℝ} (h : retainedEnergyShell E₀ E₁ C₁ C₀ p ≠ 0) :
    E₀ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ C₀ := by
  unfold retainedEnergyShell at h
  constructor
  · by_contra hh
    have hs := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge hh)) (sub_nonneg.mpr hE.le)
    exact h (by rw [smoothTransition.zero_of_nonpos hs,zero_mul])
  · by_contra hh
    have hs := div_nonpos_of_nonpos_of_nonneg
      (show C₀-p.1-p.2 ≤ 0 by linarith only [le_of_not_ge hh]) (sub_nonneg.mpr hC.le)
    exact h (by rw [smoothTransition.zero_of_nonpos hs,mul_zero])

/-- On the closed central strip the exterior multiplier is zero. -/
theorem retainedEnergy_exterior_zero {E₀ E₁ C₁ C₀ : ℝ} (hE : E₀ < E₁) (hC : C₁ < C₀)
    {p : ℝ × ℝ} (h : p.1+p.2 ∈ Icc E₁ C₁) :
    1-retainedEnergyShell E₀ E₁ C₁ C₀ p = 0 := by
  unfold retainedEnergyShell
  rw [smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hE)).mpr (by linarith only [h.1])),
    smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hC)).mpr (by linarith only [h.2]))]
  norm_num

/-- Even off the physical quadrant a nonzero middle cutoff forces
strictly positive energy in both coordinates. -/
private theorem retainedEnergy_lower {E₀ ρ₀ ρ ε U V : ℝ} (hE : 0 < E₀)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hρ' : ρ < 1) (hε : 0 < ε)
    (hεE : ε ≤ (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2)) (hS : E₀ ≤ U+V)
    (h : 1-retainedEnergyRatio ρ ε U V-retainedEnergyRatio ρ ε V U ≠ 0) :
    retainedEnergyFloor E₀ ρ₀ ≤ U := by
  have hρp := hρ₀.trans_le hρ
  have hneg : (ρ^2-1)*(U+V) < 0 := by
    exact mul_neg_of_neg_of_pos
      (by nlinarith only [mul_pos (sub_pos.mpr hρ') (show 0 < 1+ρ by positivity)])
      (hE.trans_le hS)
  have hguard : ρ^2*V-U ≤ ε := by
    by_contra hh
    have hr : retainedEnergyRatio ρ ε V U = 1 :=
      smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith only [lt_of_not_ge hh]))
    have hl : retainedEnergyRatio ρ ε U V = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith only [hneg,lt_of_not_ge hh,hε]) hε.le)
    exact h (by rw [hr,hl]; ring)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+ρ^2)
  calc
    _ = ρ^2*E₀-(ρ^2-ρ₀^2)*E₀/(1+ρ₀^2) := by
      unfold retainedEnergyFloor
      field_simp
      ring
    _ ≤ ρ^2*E₀-ε := by linarith only [hεE]
    _ ≤ _ := by linarith only [hguard,mul_le_mul_of_nonneg_left hS (sq_nonneg ρ)]

theorem retainedEnergy_closed_support {E₀ E₁ C₁ C₀ ρ₀ ρ ε : ℝ}
    (hE₀ : 0 < E₀) (hE : E₀ < E₁) (hC : C₁ < C₀)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hρ' : ρ < 1) (hε : 0 < ε)
    (hεE : ε ≤ (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2)) :
    tsupport (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) ⊆
      Icc (retainedEnergyFloor E₀ ρ₀) C₀ ×ˢ Icc (retainedEnergyFloor E₀ ρ₀) C₀ := by
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  intro p hp
  change retainedEnergyShell E₀ E₁ C₁ C₀ p *
    (1-retainedEnergyRatio ρ ε p.1 p.2-retainedEnergyRatio ρ ε p.2 p.1) ≠ 0 at hp
  have hs := retainedEnergy_shell_guard hE hC (left_ne_zero_of_mul hp)
  have hr := right_ne_zero_of_mul hp
  have hU := retainedEnergy_lower hE₀ hρ₀ hρ hρ' hε hεE hs.1 hr
  have hV := retainedEnergy_lower hE₀ hρ₀ hρ hρ' hε hεE
    (show E₀ ≤ p.2+p.1 by rw [add_comm]; exact hs.1)
    (by intro h; apply hr; linarith only [h])
  have hpos : 0 < retainedEnergyFloor E₀ ρ₀ := by unfold retainedEnergyFloor; positivity
  exact ⟨⟨hU,by linarith only [hV,hpos,hs.2]⟩,⟨hV,by linarith only [hU,hpos,hs.2]⟩⟩

/-- The global smooth cutoff meets the open-rectangle hypothesis of
the fixed-harmonic estimate, without any extra panel factors. -/
theorem retainedEnergy_panel {E₀ E₁ C₁ C₀ ρ₀ ρ ε a b c d : ℝ}
    (hE₀ : 0 < E₀) (hE : E₀ < E₁) (hC : C₁ < C₀)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ) (hρ' : ρ < 1) (hε : 0 < ε)
    (hεE : ε ≤ (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2))
    (ha : a < retainedEnergyFloor E₀ ρ₀) (hc : c < retainedEnergyFloor E₀ ρ₀)
    (hb : C₀ < b) (hd : C₀ < d) :
    ContDiff ℝ ∞ (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) ∧
    tsupport (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) ⊆ Ioo c d ×ˢ Ioo a b := by
  refine ⟨(retainedEnergy_smooth _ _ _ _ _ _).2,?_⟩
  intro p hp
  obtain ⟨hU,hV⟩ := retainedEnergy_closed_support hE₀ hE hC hρ₀ hρ hρ' hε hεE hp
  exact ⟨⟨hc.trans_le hU.1,hU.2.trans_lt hd⟩,⟨ha.trans_le hV.1,hV.2.trans_lt hb⟩⟩

/-- Exact partition into the exterior, both unequal branches and the
positive-energy middle panel, on the signed root chart itself. -/
theorem retainedEnergy_partition {e : ℝ} (a : UnequalGeometry e) (E₁ C₁ C₀ ε : ℝ)
    (p : SeparatedAmplitudeChartDot) :
    let uv := ((p 8)^2,(p 9)^2)
    (1-retainedEnergyShell a.E E₁ C₁ C₀ uv) +
      a.shellRatio true ε E₁ C₁ C₀ p + a.shellRatio false ε E₁ C₁ C₀ p +
      retainedEnergyMiddle a.E E₁ C₁ C₀ a.ρ ε uv = 1 := by
  simp only [UnequalGeometry.shellRatio,separatedRootBranchCutoffDot,ite_true,
    Bool.false_eq_true,ite_false,one_mul,separatedRightRatioCutoffDot,
    separatedLeftRatioCutoffDot,separatedEnergyShellDot,retainedEnergyMiddle,
    retainedEnergyShell,retainedEnergyRatio]
  ring

#print axioms retainedEnergy_smooth
#print axioms retainedEnergy_shell_guard
#print axioms retainedEnergy_exterior_zero
#print axioms retainedEnergy_closed_support
#print axioms retainedEnergy_panel
#print axioms retainedEnergy_partition
end Wigner.Opposing.Tube
