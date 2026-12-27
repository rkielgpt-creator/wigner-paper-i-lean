module
public import OpposingRowCellBound

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

theorem row_geometry {e c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/24) :
    ∃ l L d : ℝ, 0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB e) ≤ L*l ∧ 16*shearB e ≤ L ∧
      4*shearB e*l ≤ c ∧ 0 < L ∧ 4*Real.sqrt (shearB e)*2 ≤ L ∧
      0 < d ∧ d ≤ l/8 ∧ 2*shearB e*(d*2) ≤ 1 ∧ shearB e*(d*2)^2 < 1 := by
  have hb : 1 ≤ shearB e := by unfold shearB; nlinarith only [sq_nonneg e]
  have hb' := zero_lt_one.trans_le hb
  let l := c / (4*shearB e)
  have hl : 0 < l := by unfold l; positivity
  have hl' : l ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hb,hc'])
  let L := max (16*shearB e) (64*Real.sqrt (shearB e)/l)
  have hL : 0 < L := lt_max_of_lt_left (by positivity)
  have hLl : 64*Real.sqrt (shearB e) ≤ L*l := (div_le_iff₀ hl).mp (le_max_right _ _)
  have hcap : 4*Real.sqrt (shearB e)*2 ≤ L := by
    linarith only [hLl,mul_le_mul_of_nonneg_left hl' hL.le,Real.sqrt_nonneg (shearB e)]
  let d := l/8
  have hd : 0 < d := by unfold d; positivity
  have hc₀ : 4*shearB e*l = c := by unfold l; field_simp
  have hsm : 2*shearB e*(d*2) ≤ 1 := by unfold d; linarith only [hc₀,hc']
  have hd' : d*2 < 1 := by unfold d; linarith only [hl']
  have hs : (d*2)^2 ≤ d*2 := by nlinarith only [hd',hd]
  exact ⟨l,L,d,hl,hl',hLl,le_max_left _ _,hc₀.le,hL,hcap,hd,le_rfl,hsm,
    (mul_le_mul_of_nonneg_left hs hb'.le).trans_lt (by linarith only [hsm])⟩

theorem row_exterior_cutoff {E₀ E₁ C₁ C₀ : ℝ} (hE : E₀ < E₁) (hC : C₁ < C₀) :
    let E := energyExterior E₀ E₁ C₁ C₀
    ContDiff ℝ ∞ E ∧ (∀ p, |E p| ≤ 1) ∧
    ∀ a b : ℝ, E₁ ≤ a → b ≤ C₁ → ∀ U V, 0 < U → 0 < V → E (U,V) ≠ 0 →
      U+V ≤ a ∨ b ≤ U+V := by
  refine ⟨contDiff_const.sub (retainedEnergy_smooth E₀ E₁ C₁ C₀ 0 0).1,?_,?_⟩
  · intro p
    have h₀ : 0 ≤ retainedEnergyShell E₀ E₁ C₁ C₀ p :=
      mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    have h₁ : retainedEnergyShell E₀ E₁ C₁ C₀ p ≤ 1 :=
      (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
        (smoothTransition.le_one _)
    exact (abs_of_nonneg (sub_nonneg.mpr h₁)).le.trans (sub_le_self _ h₀)
  · intro a b ha hb U V _ _ h
    by_contra! hh
    exact h (retainedEnergy_exterior_zero hE hC ⟨ha.trans hh.1.le,hh.2.le.trans hb⟩)

theorem row_live {R D : ℝ} {K k : ℕ} (hk : k ∈ liveDetunings R D K) :
    (2:ℝ)^k ≤ R ∧ 0 < unequalEta k ∧ unequalEta k ≤ D ∧ 1 ≤ R*unequalEta k := by
  obtain ⟨_,hkR,hkD⟩ := live_detunings_iff.mp hk
  refine ⟨hkR,(unequalEta_mem k).1,hkD,?_⟩
  rw [unequalEta,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact hkR

#print axioms row_geometry
#print axioms row_exterior_cutoff
#print axioms row_live
end Wigner.Opposing.Tube
