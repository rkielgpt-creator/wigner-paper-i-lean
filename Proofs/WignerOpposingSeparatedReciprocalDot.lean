module
public import WignerOpposingSeparatedGPhaseDot
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! A globally smooth reciprocal for the genuinely separated g-phase.
The clipping is exact on the retained enlarged support. All compact-chart
derivatives are bounded including at reciprocal time v=0 (q → ∞). -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set
open scoped ContDiff

def separatedPositiveReplacementDot (c x : ℝ) : ℝ :=
  c + smoothTransition ((x-c)/c)*(x-c)

theorem separatedPositiveReplacement_ge_dot {c : ℝ} (hc : 0 < c) (x : ℝ) :
    c ≤ separatedPositiveReplacementDot c x := by
  unfold separatedPositiveReplacementDot
  by_cases h : x ≤ c
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc.le)]
    simp
  · have hh : 0 ≤ x-c := sub_nonneg.mpr (le_of_not_ge h)
    exact le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) hh)

theorem separatedPositiveReplacement_eq_dot {c x : ℝ} (hc : 0 < c)
    (hx : 2*c ≤ x) : separatedPositiveReplacementDot c x = x := by
  unfold separatedPositiveReplacementDot
  have h : 1 ≤ (x-c)/c := (le_div_iff₀ hc).mpr (by linarith)
  rw [smoothTransition.one_of_one_le h]
  ring

theorem separatedPositiveReplacement_smooth_dot (c : ℝ) :
    ContDiff ℝ ∞ (separatedPositiveReplacementDot c) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => (x-c)/c) := by fun_prop
  have h' : ContDiff ℝ ∞ (fun x : ℝ => x-c) := by fun_prop
  unfold separatedPositiveReplacementDot
  exact contDiff_const.add ((smoothTransition.contDiff.comp h).mul h')

/-- Coordinates: v=1/τ, eta, g, signed sqrt U, signed sqrt V, theta. -/
abbrev SeparatedRootPointDot := Fin 6 → ℝ

def separatedNormalizedRadDot (b : ℝ) (p : SeparatedRootPointDot) : ℝ :=
  b+p 0^2+2*b*p 0*(p 1*p 2)

def separatedInvTDot (b : ℝ) (p : SeparatedRootPointDot) : ℝ :=
  p 0/(2*Real.sqrt (separatedPositiveReplacementDot (b/4)
    (separatedNormalizedRadDot b p)))

def separatedBracketExtendedDot (b : ℝ) (p : SeparatedRootPointDot) : ℝ :=
  (1/2-separatedInvTDot b p)*(p 3)^2+
    (1/2+separatedInvTDot b p)*(p 4)^2+p 3*p 4*Real.cos (p 5)

def separatedReciprocalDot (b d₀ : ℝ) (p : SeparatedRootPointDot) : ℂ :=
  ((separatedPositiveReplacementDot d₀ (separatedBracketExtendedDot b p))⁻¹ : ℝ)

theorem separatedInvT_smooth_dot {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ ∞ (separatedInvTDot b) := by
  have hrad : ContDiff ℝ ∞ (separatedNormalizedRadDot b) := by
    unfold separatedNormalizedRadDot; fun_prop
  have hR := (separatedPositiveReplacement_smooth_dot (b/4)).comp hrad
  have hs := hR.sqrt (fun p => ne_of_gt ((by positivity : 0 < b/4).trans_le
    (separatedPositiveReplacement_ge_dot (by positivity : 0 < b/4) _)))
  have hv : ContDiff ℝ ∞ (fun p : SeparatedRootPointDot => p 0) := by fun_prop
  unfold separatedInvTDot
  refine hv.div (contDiff_const.mul hs) (fun p => ?_)
  exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr
    ((by positivity : 0 < b/4).trans_le
      (separatedPositiveReplacement_ge_dot (by positivity : 0 < b/4) _))).ne'

theorem separatedBracketExtended_smooth_dot {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ ∞ (separatedBracketExtendedDot b) := by
  have ht := separatedInvT_smooth_dot hb
  have hX : ContDiff ℝ ∞ (fun p : SeparatedRootPointDot => (p 3)^2) := by fun_prop
  have hY : ContDiff ℝ ∞ (fun p : SeparatedRootPointDot => (p 4)^2) := by fun_prop
  have hXY : ContDiff ℝ ∞ (fun p : SeparatedRootPointDot =>
      p 3*p 4*Real.cos (p 5)) := by fun_prop
  unfold separatedBracketExtendedDot
  exact (((contDiff_const.sub ht).mul hX).add ((contDiff_const.add ht).mul hY)).add hXY

theorem separatedReciprocal_smooth_dot {b d₀ : ℝ} (hb : 0 < b) (hd : 0 < d₀) :
    ContDiff ℝ ∞ (separatedReciprocalDot b d₀) := by
  have h := (separatedPositiveReplacement_smooth_dot d₀).comp
    (separatedBracketExtended_smooth_dot hb)
  have hi := h.inv (fun p => ne_of_gt (hd.trans_le
    (separatedPositiveReplacement_ge_dot hd _)))
  unfold separatedReciprocalDot
  exact Complex.ofRealCLM.contDiff.comp hi

theorem separatedInvT_actual_dot {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (p : SeparatedRootPointDot) (hv : p 0=1/τ) (hγ : |p 1*p 2| ≤ τ/4) :
    separatedInvTDot b p=1/angularT b τ (p 1*p 2) := by
  have hg := (abs_le.mp hγ).1
  have hrec : (-(1/4):ℝ) ≤ (p 1*p 2)/τ := by
    apply (le_div_iff₀ hτ).mpr
    linarith
  have hRad : b/2 ≤ separatedNormalizedRadDot b p := by
    unfold separatedNormalizedRadDot
    rw [hv]
    have h := mul_le_mul_of_nonneg_left hrec (show 0 ≤ 2*b by positivity)
    have h' : -(b/2) ≤ 2*b*(1/τ)*(p 1*p 2) := by
      calc
        _ = 2*b*(-(1/4):ℝ) := by ring
        _ ≤ 2*b*((p 1*p 2)/τ) := h
        _ = _ := by ring
    linarith [sq_nonneg (1/τ)]
  have hRad0 : 0 ≤ separatedNormalizedRadDot b p :=
    (by positivity : 0 ≤ b/2).trans hRad
  have hr : 1+b*τ^2+2*b*τ*(p 1*p 2)=τ^2*separatedNormalizedRadDot b p := by
    unfold separatedNormalizedRadDot
    rw [hv]
    field_simp [hτ.ne']; ring
  have hs : angularT b τ (p 1*p 2) =
      τ*(2*Real.sqrt (separatedNormalizedRadDot b p)) := by
    unfold angularT
    rw [hr,Real.sqrt_mul (sq_nonneg τ),Real.sqrt_sq hτ.le]
    ring
  unfold separatedInvTDot
  rw [separatedPositiveReplacement_eq_dot (by positivity : 0 < b/4)
    (by linarith : 2*(b/4) ≤ separatedNormalizedRadDot b p),hv,hs]
  field_simp [hτ.ne',show Real.sqrt (separatedNormalizedRadDot b p) ≠ 0 by
    exact (Real.sqrt_pos.mpr ((by positivity : 0 < b/2).trans_le hRad)).ne']

theorem separatedReciprocal_actual_dot {b d₀ τ : ℝ} (hb : 0 < b) (hd : 0 < d₀)
    (hτ : 0 < τ) (p : SeparatedRootPointDot) (hv : p 0=1/τ)
    (hγ : |p 1*p 2| ≤ τ/4)
    (hD : 2*d₀ ≤ separatedRootBracketDot (angularT b τ (p 1*p 2)) (p 3) (p 4) (p 5)) :
    separatedReciprocalDot b d₀ p *
      (separatedRootBracketDot (angularT b τ (p 1*p 2)) (p 3) (p 4) (p 5) : ℂ)=1 := by
  have hB : separatedBracketExtendedDot b p =
      separatedRootBracketDot (angularT b τ (p 1*p 2)) (p 3) (p 4) (p 5) := by
    unfold separatedBracketExtendedDot separatedRootBracketDot
    rw [separatedInvT_actual_dot hb hτ p hv hγ]
  unfold separatedReciprocalDot
  rw [hB,separatedPositiveReplacement_eq_dot hd hD]
  have hpos : 0 < separatedRootBracketDot (angularT b τ (p 1*p 2)) (p 3) (p 4) (p 5) :=
    (by positivity : 0 < 2*d₀).trans_le hD
  push_cast
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- All mixed root/detuning derivatives are controlled uniformly on a
fixed parameter compactum, not on the growing τ chart. -/
theorem separatedReciprocal_uniform_jets_dot {b d₀ : ℝ} (hb : 0 < b) (hd : 0 < d₀)
    (K : Set SeparatedRootPointDot) (hK : IsCompact K) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ K, ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (separatedReciprocalDot b d₀) p‖ ≤ B := by
  have hs := separatedReciprocal_smooth_dot hb hd
  have hB : ∀ j : ℕ, ∃ C : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (separatedReciprocalDot b d₀) p‖ ≤ C := by
    intro j
    exact hK.exists_bound_of_continuousOn
      (hs.continuous_iteratedFDeriv (m:=j) (by simp)).continuousOn
  choose C hC using hB
  let B := 1+∑ j ∈ Finset.range (N+1), |C j|
  have hBpos : 0 < B := by
    unfold B
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨B,hBpos,?_⟩
  intro p hp j hj
  apply (hC j p hp).trans
  have hin : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hsum : |C j| ≤ ∑ i ∈ Finset.range (N+1), |C i| :=
    Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) hin
  unfold B
  linarith [le_abs_self (C j)]

/-- The chart line uses unit coefficient in g, so restricting full
Fréchet derivative bounds loses no scale. -/
def separatedGDirectionDot : SeparatedRootPointDot := Pi.single 2 1

def separatedGLineMapDot : ℝ →L[ℝ] SeparatedRootPointDot :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight separatedGDirectionDot

theorem separatedGLineMap_apply_dot (g : ℝ) :
    separatedGLineMapDot g = g • separatedGDirectionDot := by
  simp [separatedGLineMapDot,ContinuousLinearMap.smulRight_apply]

theorem separatedGDirection_norm_dot : ‖separatedGDirectionDot‖ = 1 := by
  simp [separatedGDirectionDot,Pi.norm_single]

theorem separatedG_line_jet_dot {F : SeparatedRootPointDot → ℂ}
    (hF : ContDiff ℝ ∞ F) (p : SeparatedRootPointDot) (g : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun x => F (p+separatedGLineMapDot x)) g‖ ≤
      ‖iteratedFDeriv ℝ n F (p+separatedGLineMapDot g)‖ := by
  let H : SeparatedRootPointDot → ℂ := fun x => F (p+x)
  have hH : ContDiff ℝ ∞ H := hF.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change ‖(iteratedFDeriv ℝ n (H ∘ separatedGLineMapDot) g) (fun _ => 1)‖ ≤ _
  rw [separatedGLineMapDot.iteratedFDeriv_comp_right hH g (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    separatedGLineMap_apply_dot,one_smul]
  unfold H
  rw [iteratedFDeriv_comp_add_left]
  have hh := (iteratedFDeriv ℝ n F (p+separatedGLineMapDot g)).le_opNorm
    (fun _ : Fin n => separatedGDirectionDot)
  simpa only [separatedGLineMap_apply_dot,separatedGDirection_norm_dot,Finset.prod_const_one,mul_one] using hh

#print axioms separatedPositiveReplacement_ge_dot
#print axioms separatedPositiveReplacement_eq_dot
#print axioms separatedPositiveReplacement_smooth_dot
#print axioms separatedInvT_smooth_dot
#print axioms separatedBracketExtended_smooth_dot
#print axioms separatedReciprocal_smooth_dot
#print axioms separatedInvT_actual_dot
#print axioms separatedReciprocal_actual_dot
#print axioms separatedReciprocal_uniform_jets_dot
#print axioms separatedGLineMap_apply_dot
#print axioms separatedGDirection_norm_dot
#print axioms separatedG_line_jet_dot

end Wigner.Opposing.Tube
