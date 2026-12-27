module
public import OpposingWideCost

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell
open Flandrin.OpposingCutoff.Small (annularMask)
open scoped Real

/-- Only the right input tail is needed. An arbitrary fixed polynomial
loss in the relative detuning scale is allowed. -/
def WideLocalization (e L l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) : Prop :=
  ∃ a b D : ℝ, ∃ m : ℕ, 0 < a ∧ 0 < b ∧ 0 ≤ D ∧
    ∀ (R q K : ℝ) (hR : 1 ≤ R), 0 < q → q ≤ 4*l → c/8 ≤ K → 4 ≤ R*q →
    let H := retainedWideOp e L R l c q K hR j χ
    let P := ((annularMask a (b*(1+K))).physical 4 (q*√R)).position
    ‖H - H.comp P‖ ≤ D*(2+K)^m / (R*q)

/-- The full larger-relative-detuning portion of the original integral,
uniform over every scale, from one polynomially weighted localization. -/
theorem retained_wide_from_localization {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hloc : WideLocalization e L l c j χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
    ‖retainedIntegral (retainedAction e R hR j χ) (retainedLowWide e L R l c)‖ ≤ C := by
  obtain ⟨a,b,D,m,ha,hb',hD,hL⟩ := hloc
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (4*b/(a/2)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (half_pos ha),mul_comm _ (a/2)] at hw
  let B := 128*Tail.budget e 1
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (Tail.budget_nonneg _ zero_le_one)
  obtain ⟨C,hC,hcost⟩ := wide_cost_sum w m hB hD hc
  refine ⟨C,hC,?_⟩
  intro R hR
  have hR' := zero_lt_one.trans_le hR
  have hi : Integrable (retainedAction e R hR j χ) volume :=
    weightedPhysicalTube_integrable_four (R:=R) χ he (inv_pos.mpr hR')
      (inv_le_one_of_one_le₀ hR) hδ hj hχ hb hz
  obtain ⟨I,J,hI,hJ,hs⟩ := retained_wide_integral (L:=L) hR hl hc hsmall hδ hz hi
  have hb₁ (x : ℝ) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hb x).1]; exact (hb x).2
  rw [hs]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) (hcost J (fun k hk => (hJ k hk).1)))
  intro k hk
  let H := fun i => retainedWideOp e L R l c (dyadic i) (dyadic k) hR j χ
  exact wide_row_bound ha hb' hR' hB hD hw.le k e H (fun i hi => (hI i hi).1)
    (fun i _ => retained_wide_bound hR hl hc hsmall (dyadic_pos i) (dyadic_pos k) hδ hj hb₁ hz)
    (fun _ _ => retained_wide_swap _ _ _ _ _ _ _ _ _ _)
    (fun i hi hlarge => hL R _ _ hR (dyadic_pos i) (hI i hi).2 (hJ k hk).1 hlarge)

#print axioms retained_wide_from_localization
end Wigner.Opposing.Tube
