module
public import LocalShiftEstimate

@[expose] public section

/-! A normalized dyadic piece with two arbitrary character frequencies. -/

noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Set
open scoped Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : ℝ} {ψ χ : ℝ → ℂ}

def axisPiece (ψ : ℝ → ℂ) (a : ℝ) (f : ℝ → H) : H :=
  ∫ x, (ψ x * shiftCharacterDot a x) • f x

def productPiece (ψ χ : ℝ → ℂ) (a b : ℝ) (u : ℝ → ℝ → H) : H :=
  axisPiece χ b (fun s => axisPiece ψ a (fun t => u t s))

theorem LocalBump.axis_window (hb : LocalBump ψ P) (a : ℝ) (f : ℝ → H) :
    axisPiece ψ a f = ∫ t in (-2:ℝ)..2, (ψ t * shiftCharacterDot a t) • f t := by
  rw [axisPiece,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp [hb.support t ht]

theorem LocalBump.axis_bound (hb : LocalBump ψ P) (a : ℝ) (f : ℝ → H)
    {C : ℝ} (h : ∀ t ∈ Icc (-2:ℝ) 2, ‖f t‖ ≤ C) :
    ‖axisPiece ψ a f‖ ≤ 4 * P * C := by
  rw [hb.axis_window]
  have h' (t : ℝ) (ht : t ∈ Ι (-2:ℝ) 2) :
      ‖(ψ t * shiftCharacterDot a t) • f t‖ ≤ P * C := by
    rw [norm_smul,norm_mul,shiftCharacter_norm_dot,mul_one]
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le (by norm_num)] at ht'
    exact mul_le_mul (hb.bound t) (h t ht') (norm_nonneg _) hb.nonneg
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h').trans_eq ?_
  norm_num
  ring

theorem LocalBump.axis_continuous (hb : LocalBump ψ P) (a : ℝ) (u : ℝ → ℝ → H)
    (hu : Continuous (Function.uncurry u)) :
    Continuous (fun s => axisPiece ψ a (fun t => u t s)) := by
  simp_rw [hb.axis_window]
  have hc := hb.cont
  have hv := hu.comp (continuous_snd.prodMk continuous_fst)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => (ψ p.2 * shiftCharacterDot a p.2) • u p.2 p.1)
  exact ((hc.comp continuous_snd).mul (by unfold shiftCharacterDot; fun_prop)).smul hv

theorem LocalBump.axis_sub (hb : LocalBump ψ P) (a : ℝ) (f g : ℝ → H)
    (hf : Continuous f) (hg : Continuous g) :
    axisPiece ψ a f - axisPiece ψ a g = axisPiece ψ a (fun x => f x - g x) := by
  have ha : Continuous fun x => ψ x * shiftCharacterDot a x :=
    hb.cont.mul (by unfold shiftCharacterDot; fun_prop)
  rw [hb.axis_window,hb.axis_window,hb.axis_window,← intervalIntegral.integral_sub
    (f := fun t => (ψ t * shiftCharacterDot a t) • f t)
    (g := fun t => (ψ t * shiftCharacterDot a t) • g t)
    ((ha.smul hf).intervalIntegrable _ _) ((ha.smul hg).intervalIntegrable _ _)]
  simp only [smul_sub]

theorem LocalBump.product_diff (hb : LocalBump ψ P) (hc : LocalBump χ P)
    (a b : ℝ) (u v : ℝ → ℝ → H)
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    {C : ℝ} (h : ∀ t ∈ Icc (-2:ℝ) 2, ∀ s ∈ Icc (-2:ℝ) 2, ‖u t s - v t s‖ ≤ C) :
    ‖productPiece ψ χ a b u - productPiece ψ χ a b v‖ ≤ 4 * P * (4 * P * C) := by
  rw [productPiece,productPiece,hc.axis_sub b _ _ (hb.axis_continuous a u hu)
    (hb.axis_continuous a v hv)]
  apply hc.axis_bound
  intro s hs
  rw [hb.axis_sub a (fun t => u t s) (fun t => v t s) (hu.comp (continuous_id.prodMk continuous_const))
    (hv.comp (continuous_id.prodMk continuous_const))]
  exact hb.axis_bound a _ (fun t ht => h t ht s hs)

#print axioms LocalBump.axis_bound
#print axioms LocalBump.product_diff
end Wigner.SupplementPV
