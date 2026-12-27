module
public import OpposingRetainedGeometry

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

/-- Select the frequency breakpoint once, then all geometric data and
the support radius. No abstract chart, padding or band hypotheses are
left in the two unequal-energy operator estimates. -/
theorem retained_unequal_selection {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, ∀ l L E₀ C₀ ρ : ℝ,
      0 < l → l ≤ 1/2 → 64*Real.sqrt (shearB e) ≤ L*l → 0 < E₀ →
      0 ≤ ρ → ρ ≤ 1/4 → ρ ≤ separatedSlopeLowerDot l/2 →
    ∃ d : ℝ, 0 < d ∧
      ∀ (j : ℕ) (left : Bool) (ε E₁ C₁ : ℝ), j ≤ 2 → 0 < ε → E₀ < E₁ → C₁ < C₀ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-d) d →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ N K : ℕ, RetainedScales n R N K →
      ∃ T : PhysOp 4, ‖T‖ ≤ C ∧ RetainedSelectionRealization e L R l j χ n N K
        (retainedRatioPanel E₀ ρ left ε E₁ C₁ C₀) T := by
  obtain ⟨r,hr,hGeo⟩ := unequal_cartesian_dyadic_sum he
  obtain ⟨n,hn⟩ := retained_frequency_start hr
  refine ⟨n,?_⟩
  intro l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  obtain ⟨a,haL,haE,haρ,hat,haz,hag,haG,haU,hbox,hlarge⟩ :=
    retained_geometry (C₀:=C₀) hl hl' hL hE hρ hρ₁ hρ₂ n
  have hq := unequalQ_one_le n
  obtain ⟨d,hd,hRows⟩ := hGeo a l (2*unequalQ n) hat.le haz.le
    (by linarith) haU.ge (haz.le.trans hl') (by linarith) hlarge
  refine ⟨d,hd,?_⟩
  intro j left ε E₁ C₁ hj hε hE' hC χ hχ hχs
  have hgs (x : ℝ) (hx : retainedShell x ≠ 0) : 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀ := by
    rw [hag,haG,show (2:ℝ)*(1/4) = 1/2 by norm_num]
    exact retained_shell_support _ hx
  obtain ⟨C,hC0,hT⟩ := hRows j left ε E₁ C₁ C₀ hj hε (haE.trans_lt hE') hC hbox
    χ retainedCut (retainedIntermediate l n) retainedShell retainedShell
    hχ hχs retained_cut_smooth retained_cut_one retained_cut_zero
    (retained_intermediate_smooth _ _) retained_shell_smooth retained_shell_smooth hgs
  refine ⟨C,hC0,?_⟩
  intro R hR N K hS
  have hp (m : ℕ) (hm : m ∈ Finset.Ioc n N) :
      (unequalQ m)^2 ≤ R ∧ a.τ₀ ≤ unequalQ m/2 ∧ 1/unequalQ m ≤ r :=
    ⟨hS.frequency m hm,by linarith only [hat,hl',unequalQ_one_le m],
      hn m (Finset.mem_Ioc.mp hm).1.le⟩
  unfold RetainedSelectionRealization
  rw [← haL,← haE,← haρ]
  exact hT R hR (Finset.range K) (Finset.Ioc n N) (fun _ => Finset.range K) hp

#print axioms retained_unequal_selection
end Wigner.Opposing.Tube
