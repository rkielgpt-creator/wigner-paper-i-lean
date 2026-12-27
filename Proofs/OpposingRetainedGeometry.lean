module
public import OpposingRetainedRemainder

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

/-- Actual dilation and padded chart constants. The size of the
intermediate interval is fixed before choosing the padded box. -/
theorem retained_geometry {e l L E C₀ ρ : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hL : 64*Real.sqrt (shearB e) ≤ L*l) (hE : 0 < E) (hρ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1/4) (hρ₂ : ρ ≤ separatedSlopeLowerDot l/2) (n : ℕ) :
    ∃ a : UnequalGeometry e, a.L = L ∧ a.E = E ∧ a.ρ = ρ ∧ a.τ₀ = l ∧
      2*a.z₀ = l ∧ a.g₀ = 1/4 ∧ a.G₀ = 2 ∧ a.U₀ = 2*unequalQ n ∧
      C₀ ≤ a.M₀^2 ∧ 4*Real.sqrt (shearB e)*a.G₀ ≤ a.L := by
  have hb : 0 < shearB e := by unfold shearB; positivity
  have hL0 : 0 < L := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hL) hl.le
  have hx : 4*Real.sqrt (shearB e)*2/L ≤ l/2*(1/4) := by
    rw [div_le_iff₀ hL0]
    linarith only [hL]
  have hq := unequalQ_one_le n
  have hπ := Real.pi_pos
  let M₀ := 2*unequalQ n + 2*Real.pi + |C₀| + 1
  have hM₁ : 1 ≤ M₀ := by unfold M₀; linarith [abs_nonneg C₀]
  have hMU : 2*unequalQ n ≤ M₀ := by unfold M₀; linarith [abs_nonneg C₀]
  have hMθ : 2*Real.pi ≤ M₀ := by unfold M₀; linarith [abs_nonneg C₀]
  have hC : C₀ ≤ M₀^2 := by
    have hc : C₀ ≤ M₀ := by unfold M₀; linarith [le_abs_self C₀]
    exact hc.trans (by nlinarith [mul_le_mul_of_nonneg_right hM₁ (zero_le_one.trans hM₁)])
  refine ⟨⟨L,l,l/2,1/4,2*unequalQ n,2,M₀,M₀+1,M₀+2,M₀+2,E,ρ,
    hL0,hl,by positivity,by norm_num,hE,hρ,hρ₁,hρ₂,hM₁,hMU,by linarith,hMθ,
    by linarith only [hx,hM₁,hl'],hx,by linarith,by linarith,by linarith⟩,
    rfl,rfl,rfl,rfl,by dsimp;ring,rfl,rfl,rfl,hC,?_⟩
  dsimp only
  have hm := mul_le_mul_of_nonneg_left hl' hL0.le
  linarith only [hL,hm,hL0]

theorem retained_ratio_exists {l : ℝ} (hl : 0 < l) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ ρ ≤ separatedSlopeLowerDot l/2 := by
  have ht := (separatedT_lower_dot (b:=1) (γ:=0) le_rfl hl le_rfl
    (by rw [abs_zero];positivity)).1
  have hp : 0 < separatedSlopeLowerDot l := by
    unfold separatedSlopeLowerDot
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) ht)
  exact ⟨min (1/4) (separatedSlopeLowerDot l/2),by positivity,min_le_left _ _,min_le_right _ _⟩

theorem retained_frequency_start {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → 1/unequalQ m ≤ r := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ)<2)
  refine ⟨n,?_⟩
  intro m hm
  have hq := zero_lt_one.trans_le (unequalQ_one_le m)
  have h : 1/r ≤ unequalQ m := hn.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
  rw [div_le_iff₀ hr] at h
  rw [div_le_iff₀ hq,mul_comm]
  exact h

#print axioms retained_geometry
#print axioms retained_ratio_exists
#print axioms retained_frequency_start
end Wigner.Opposing.Tube
