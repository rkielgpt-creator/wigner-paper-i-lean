module
public import WignerSupplementActualOddLegPairingDot

@[expose] public section

/-! Final literal central odd×odd transport. The only remaining
analytic premise is an explicitly uniform normalized CLM bound
for the actual finite masks in both scale orientations. The
profile parameters, actual physical graph and determinant
amplitude are not replaced by assumptions about a different
operator. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology

def actualOddMaskDot (strict : Bool) (J : ℕ) : Finset MaskIndex :=
  if strict then oddStrictOrderedMaskDot J else oddOrderedMaskDot J

def actualOddLeftDot (r R : ℝ) (n : ℕ) : MaskIndex → ℝ → ℂ :=
  orderedProfileLeftDot (actualCentralOddProfileDot r R n)

def actualOddRightDot (r R : ℝ) (n : ℕ) : MaskIndex → ℝ → ℂ :=
  orderedProfileRightDot (actualCentralOddProfileDot r R n)

/-- Exact normalized operator premise on the actual finite odd
profiles. Every R≥1, cutoff index n, truncation J and both
character frequencies share the *same* constant B. The extended
family is allowed to be any globally strongly continuous one
agreeing on the actual local support, so the checked smooth
actual-family extension is a direct input when selected. -/
def ActualOddMaskOperatorBoundDot (d : ℕ) (ε r A B : ℝ)
    (strict : Bool) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ n J : ℕ,
    ∃ U : LocalFamily d,
      ∃ (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
        (hψ : ∀ p ∈ actualOddMaskDot strict J, LocalBump (actualOddLeftDot r R n p) A)
        (hχ : ∀ p ∈ actualOddMaskDot strict J, LocalBump (actualOddRightDot r R n p) A),
        (∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
          U p.1 p.2 = physical (graphLocalQuadraticDot
            (opposingGraphPlusDot d ε) (opposingGraphMinusDot d ε) p)) ∧
        ∀ a b : ℝ, ‖finiteLocalMaskCLMDot U (actualOddMaskDot strict J)
          (actualOddLeftDot r R n) (actualOddRightDot r R n)
          A a b r hU hψ hχ‖ ≤ B

/-- Normalize the frequency coordinates once, so the actual
original oddLeg finite truncation has the same base radius. -/
def ActualCentralOddNormalizedControlDot (d : ℕ) (ε A : ℝ) : Prop :=
  ∃ r₁ «B₊» «B₋» : ℝ, 0 < r₁ ∧ 0 ≤ «B₊» ∧ 0 ≤ «B₋» ∧
    ∀ r : ℝ, 0 < r → r ≤ r₁ →
      ActualOddMaskOperatorBoundDot d ε r A «B₊» false ∧
      ActualOddMaskOperatorBoundDot d (-ε) r A «B₋» true

def ActualOddMaskFormBoundDot (d : ℕ) (ε r C : ℝ)
    (strict : Bool) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ n J : ℕ, ∀ u v : PhysicalH d,
    IsSchwartzWave u → IsSchwartzWave v →
    ‖literalOpposingMaskWeylDot ε (actualOddMaskDot strict J)
      (actualOddLeftDot r R n) (actualOddRightDot r R n)
      (2*Real.pi*R) (2*Real.pi*R) r u v‖ ≤ C*‖v‖*‖u‖

/-- The fixed smooth determinant insertion supplies an actual
form bound from the corresponding normalized CLM datum. -/
theorem actualOddMask_form_from_operator_dot (d : ℕ) (ε : ℝ) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ A B : ℝ, 0 ≤ B → ∀ strict : Bool,
          ActualOddMaskOperatorBoundDot d ε r A B strict →
          ActualOddMaskFormBoundDot d ε r (C*B) strict := by
  obtain ⟨r₀,C,hr₀,hC,h⟩ := literalOpposingMaskWeyl_uniform_dot d ε
  refine ⟨r₀,C,hr₀,hC,?_⟩
  intro r hr hrr A B hB strict hnorm R hR n J u v hu hv
  obtain ⟨U,hU,hψ,hχ,hUeq,hB'⟩ := hnorm R hR n J
  refine (h r hr hrr U _ _ _ A B hB hU hψ hχ hUeq hB'
    (2*Real.pi*R) (2*Real.pi*R) v u hu hv).trans_eq ?_
  ring

/-- The diagonal is in the plus mask, and the strict reverse mask
uses the exact sign-reflected symbol. The finite oddLeg scalar
prefactor is retained quantitatively. -/
theorem actualOddLeg_finiteControl_from_masks_dot (d : ℕ) (ε w A «C₊» «C₋» : ℝ)
    (hw : 0 < w) («hC₊» : 0 ≤ «C₊») («hC₋» : 0 ≤ «C₋»)
    (hprof : ∀ R : ℝ, 1 ≤ R → ∀ n i : ℕ,
      LocalBump (actualCentralOddProfileDot (w/(4*Real.pi)) R n i) A)
    (hplus : ActualOddMaskFormBoundDot d ε (w/(4*Real.pi)) «C₊» false)
    (hminus : ActualOddMaskFormBoundDot d (-ε) (w/(4*Real.pi)) «C₋» true) :
    finiteControl d ε (oddLeg w) (oddLeg w) := by
  let C := ‖oddLegConstantDot*oddLegConstantDot‖ * («C₊»+«C₋»)
  refine ⟨C,by positivity,?_⟩
  intro R hR n J u v hu hv
  rw [actualOddLeg_pairing_two_masks_dot ε w R A hw n J
    (hprof R hR n) u v hu hv,norm_mul]
  have hp := hplus R hR n J u v hu hv
  have hm := hminus R hR n J u v hu hv
  unfold actualOddMaskDot actualOddLeftDot actualOddRightDot at hp hm
  simp only [Bool.false_eq_true,ite_false,ite_true] at hp hm
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hp hm) (norm_nonneg _)).trans_eq ?_
  unfold C
  ring

/-- The exact central odd×odd field of OddBounds, for an arbitrary
requested upper radius W. Every original R≥1, cutoff index,
truncation and Schwartz pair is included. The sole remaining
uniform analytic input is ActualCentralOddNormalizedControlDot
for the actual independent profiles. -/
theorem actualOddSquare_finiteControl_from_normalized_dot (d : ℕ) (ε A : ℝ)
    (hprof : ∀ r R : ℝ, 0 < r → r ≤ 1 → 1 ≤ R → ∀ n i : ℕ,
      LocalBump (actualCentralOddProfileDot r R n i) A)
    (hnormalized : ActualCentralOddNormalizedControlDot d ε A) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) := by
  obtain ⟨r₁,«B₊»,«B₋»,hr₁,«hB₊»,«hB₋»,hN⟩ := hnormalized
  obtain ⟨«r₊»,«C₊»,«hr₊»,«hC₊»,hP⟩ := actualOddMask_form_from_operator_dot d ε
  obtain ⟨«r₋»,«C₋»,«hr₋»,«hC₋»,hM⟩ := actualOddMask_form_from_operator_dot d (-ε)
  intro W hW
  let r := min r₁ (min «r₊» (min «r₋» (min 1 (W/(4*Real.pi)))))
  have hr : 0 < r := lt_min hr₁ (lt_min «hr₊» (lt_min «hr₋»
    (lt_min one_pos (by positivity))))
  have h₁ : r ≤ r₁ := min_le_left _ _
  have h₂ : r ≤ «r₊» := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ «r₋» := ((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_left _ _)
  have h₄ : r ≤ 1 := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ : r ≤ W/(4*Real.pi) := (((min_le_right _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have h₀ := hN r hr h₁
  let w := (4*Real.pi)*r
  have hw : 0 < w := by unfold w; positivity
  have he : w/(4*Real.pi) = r := by
    dsimp only [w]
    field_simp [Real.pi_pos.ne']
  have hwW : w ≤ W := by
    unfold w
    exact (le_div_iff₀' (by positivity : 0 < 4*Real.pi)).mp h₅
  refine ⟨w,hw,hwW,?_⟩
  apply actualOddLeg_finiteControl_from_masks_dot d ε w A («C₊»*«B₊») («C₋»*«B₋»)
    hw (by positivity) (by positivity)
  · intro R hR n i
    rw [he]
    exact hprof r R hr h₄ hR n i
  · rw [he]
    exact hP r hr h₂ A «B₊» «hB₊» false h₀.1
  · rw [he]
    exact hM r hr h₃ A «B₋» «hB₋» true h₀.2

/-- Select the exact uniform profile budget already proved,
independent of R, cutoff index, truncation and radius. -/
def actualOddProfileBudgetDot : ℝ :=
  Classical.choose actualCentralOddProfile_uniform_dot

theorem actualOddProfileBudget_spec_dot :
    0 ≤ actualOddProfileBudgetDot ∧
      ∀ r R : ℝ, 0 < r → r ≤ 1 → 1 ≤ R → ∀ n i : ℕ,
      LocalBump (actualCentralOddProfileDot r R n i) actualOddProfileBudgetDot ∧
      CancellingBump (actualCentralOddProfileDot r R n i) actualOddProfileBudgetDot ∧
      ∀ t : ℝ, |t| ≤ 1/2 ∨ 2 ≤ |t| → actualCentralOddProfileDot r R n i t = 0 :=
  Classical.choose_spec actualCentralOddProfile_uniform_dot

/-- The actual profile bounds are discharged by the selected
budget. The normalized operator bound on that exact family
is the sole remaining analytic premise. -/
theorem actualOddSquare_finiteControl_dot (d : ℕ) (ε : ℝ)
    (hN : ActualCentralOddNormalizedControlDot d ε actualOddProfileBudgetDot) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) :=
  actualOddSquare_finiteControl_from_normalized_dot d ε actualOddProfileBudgetDot
    (fun r R hr hr1 hR n i =>
      (actualOddProfileBudget_spec_dot.2 r R hr hr1 hR n i).1) hN

#print axioms actualOddMask_form_from_operator_dot
#print axioms actualOddLeg_finiteControl_from_masks_dot
#print axioms actualOddSquare_finiteControl_from_normalized_dot
#print axioms actualOddProfileBudget_spec_dot
#print axioms actualOddSquare_finiteControl_dot
end Flandrin.InverseCutoff
