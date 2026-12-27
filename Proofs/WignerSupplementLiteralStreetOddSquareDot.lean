module
public import WignerSupplementAuthorProfileCLMBridgeDot
public import ShearVacuumPhysicalBands

@[expose] public section

/-! Literal author norm adapter after the ba32aa8a source landed.
The bound in ProfileNorm may depend on the chosen positive radius r.
The square theorem only chooses one radius for each requested width
ceiling; no uniformity across different radii is needed or inferred.
No new scalar Radon, physical pairing, or Hermite/Schur estimate. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology Matrix

theorem opposingGraphPlus_eq_shearAxis_dot (d : ℕ) (ε : ℝ) :
    opposingGraphPlusDot d ε = shearAxis d ε := by
  simpa only [opposingGraphPlusDot,opposingGraphTiltDot,shearGram] using
    (gram_link d ε).symm

theorem opposingGraphMinus_eq_shearAxis_dot (d : ℕ) (ε : ℝ) :
    opposingGraphMinusDot d ε = shearAxis d (-ε) := by
  simpa only [opposingGraphPlusDot,opposingGraphMinusDot,neg_div] using
    (opposingGraphPlus_eq_shearAxis_dot d (-ε))

theorem localPhysical_eq_physicalFamily_dot {d : ℕ} (P Q : Mat d)
    (p : ℝ × ℝ) :
    localPhysical P Q p = physicalFamily P Q p := by
  apply ContinuousLinearMap.ext
  intro v
  change physicalPair P Q p.1 p.2 v = physicalFamily P Q p v
  exact physicalPair_eq_physicalFamily_apply_dot P Q p v

theorem literalProfileVector_eq_inline_dot {d : ℕ} (P Q : Mat d)
    (s : Finset MaskIndex) (R r : ℝ) (n : ℕ) (a b : ℝ) (v : PhysicalH d) :
    profileVector P Q s R r n a b v =
      separatedPhysicalVectorIntegralDot (physicalFamily P Q) s r
        (separatedAuthorBumpDot (actualCentralOddProfileDot r R n) a r)
        (separatedAuthorBumpDot (actualCentralOddProfileDot r R n) b r) v := by
  have h : localPhysical P Q = physicalFamily P Q :=
    funext (localPhysical_eq_physicalFamily_dot P Q)
  simp only [profileVector,h,normalizedOdd]
  rfl

/-- Use the literal named author operator bound at the fixed chosen
radius, with exact vector equality for the absolute index image.
The radius may influence B, not R, n, J or either frequency. -/
theorem actualOddMaskOperatorBound_of_literalProfileNorm_dot
    (d : ℕ) (hd : 0 < d) (ε : ℝ)
    (hNorm : ProfileNorm (shearAxis d ε) (shearAxis d (-ε))) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ strict : Bool,
        ActualOddMaskOperatorBoundDot d ε r actualOddProfileBudgetDot B strict := by
  let P := opposingGraphPlusDot d ε
  let Q := opposingGraphMinusDot d ε
  have hNorm' : ProfileNorm P Q := by
    simpa only [P,Q,opposingGraphPlus_eq_shearAxis_dot,
      opposingGraphMinus_eq_shearAxis_dot] using hNorm
  have hp : P.IsSymm := opposingGraphTilt_symm_dot d (ε/2)
  have hq : Q.IsSymm := opposingGraphTilt_symm_dot d (-(ε/2))
  obtain ⟨rN,hrN,hN⟩ := hNorm'
  obtain ⟨rU,U,hrU,hU,hmatch,hvector⟩ := authorOrderedCLM_exists_dot hd P Q hp hq
  let r₀ := min rN (min rU 1)
  refine ⟨r₀,lt_min hrN (lt_min hrU one_pos),?_⟩
  intro r hr hrr
  have hrN' : r ≤ rN := hrr.trans (min_le_left _ _)
  have hrU' : r ≤ rU := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r ≤ 1 := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B,hB,hM⟩ := hN r hr hrN'
  refine ⟨B,hB,?_⟩
  intro strict R hR n J
  let s := actualOddMaskDot strict J
  let ψ := actualCentralOddProfileDot r R n
  have hψ (i : ℕ) : LocalBump (ψ i) actualOddProfileBudgetDot :=
    (actualOddProfileBudget_spec_dot.2 r R hr hr1 hR n i).1
  let hL : ∀ p ∈ s, LocalBump (actualOddLeftDot r R n p) actualOddProfileBudgetDot :=
    fun p _ => orderedProfileLeft_local_dot hψ p
  let hR' : ∀ p ∈ s, LocalBump (actualOddRightDot r R n p) actualOddProfileBudgetDot :=
    fun p _ => orderedProfileRight_local_dot hψ p
  refine ⟨U,hU,hL,hR',?_,?_⟩
  · intro p hx hy
    rw [hmatch p (by linarith : |p.1| ≤ 2*rU) (by linarith : |p.2| ≤ 2*rU)]
    simp [physicalPair,mix,graphLocalQuadraticDot,P,Q]
  · intro a b
    let F := finiteLocalMaskCLMDot U s (actualOddLeftDot r R n) (actualOddRightDot r R n)
      actualOddProfileBudgetDot a b r hU hL hR'
    have he (v : PhysicalH d) : F v = profileVector P Q (absoluteOrderedMaskDot s) R r n a b v := by
      rw [literalProfileVector_eq_inline_dot]
      exact hvector r hr hrU' s ψ ψ actualOddProfileBudgetDot hψ hψ a b v
    exact hM R hR n a b (absoluteOrderedMaskDot s) F he

/-- Actual central-square oddLeg bound, now with the named author
ProfileNorm (and its exact radius-dependent constant), rather than an
unnecessarily stronger uniform norm hypothesis. -/
theorem actualOddSquare_from_literalProfileNorm_dot (d : ℕ) (hd : 0 < d) (ε : ℝ)
    (hplus : ProfileNorm (shearAxis d ε) (shearAxis d (-ε)))
    (hminus : ProfileNorm (shearAxis d (-ε)) (shearAxis d (-(-ε)))) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) := by
  obtain ⟨«rN₊»,«hrN₊»,«hN₊»⟩ :=
    actualOddMaskOperatorBound_of_literalProfileNorm_dot d hd ε hplus
  obtain ⟨«rN₋»,«hrN₋»,«hN₋»⟩ :=
    actualOddMaskOperatorBound_of_literalProfileNorm_dot d hd (-ε) hminus
  obtain ⟨«rF₊»,«C₊»,«hrF₊»,«hC₊»,«hF₊»⟩ := actualOddMask_form_from_operator_dot d ε
  obtain ⟨«rF₋»,«C₋»,«hrF₋»,«hC₋»,«hF₋»⟩ := actualOddMask_form_from_operator_dot d (-ε)
  intro W hW
  let rN := min «rN₊» «rN₋»
  let rF := min «rF₊» «rF₋»
  let r := min rN (min rF (min 1 (W/(4*Real.pi))))
  have hrN : 0 < rN := lt_min «hrN₊» «hrN₋»
  have hrF : 0 < rF := lt_min «hrF₊» «hrF₋»
  have hr : 0 < r := lt_min hrN (lt_min hrF (lt_min one_pos (by positivity)))
  have hN : r ≤ rN := min_le_left _ _
  have hF : r ≤ rF := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : r ≤ min 1 (W/(4*Real.pi)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hr1 : r ≤ 1 := hsmall.trans (min_le_left _ _)
  have hrW : r ≤ W/(4*Real.pi) := hsmall.trans (min_le_right _ _)
  obtain ⟨«B₊»,«hB₊»,«hM₊»⟩ := «hN₊» r hr (hN.trans (min_le_left _ _))
  obtain ⟨«B₋»,«hB₋»,«hM₋»⟩ := «hN₋» r hr (hN.trans (min_le_right _ _))
  let w := (4*Real.pi)*r
  have hw : 0 < w := by dsimp [w]; positivity
  have he : w/(4*Real.pi) = r := by dsimp only [w]; field_simp [Real.pi_pos.ne']
  have hwW : w ≤ W := by
    unfold w
    exact (le_div_iff₀' (by positivity : 0 < 4*Real.pi)).mp hrW
  refine ⟨w,hw,hwW,?_⟩
  apply actualOddLeg_finiteControl_from_masks_dot d ε w actualOddProfileBudgetDot
    («C₊»*«B₊») («C₋»*«B₋») hw (by positivity) (by positivity)
  · intro R hR n i
    rw [he]
    exact (actualOddProfileBudget_spec_dot.2 r R hr hr1 hR n i).1
  · rw [he]
    exact «hF₊» r hr (hF.trans (min_le_left _ _)) actualOddProfileBudgetDot «B₊» «hB₊» false
      («hM₊» false)
  · rw [he]
    exact «hF₋» r hr (hF.trans (min_le_right _ _)) actualOddProfileBudgetDot «B₋» «hB₋» true
      («hM₋» true)

/-- Precisely the outstanding common scalar analytic hypothesis.
Every phase-space, profile, finite normalized-mask and separated-band
input here is transported from the literal author theorem, with no
new assertion of LocalStreetRadon itself. -/
theorem actualOddSquare_from_localStreetRadon_dot (d : ℕ) (hd : 0 < d)
    (h : LocalStreetRadon) (ε : ℝ) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) :=
  actualOddSquare_from_literalProfileNorm_dot d hd ε
    (shear_profile_norm hd h ε) (shear_profile_norm hd h (-ε))

#print axioms opposingGraphPlus_eq_shearAxis_dot
#print axioms opposingGraphMinus_eq_shearAxis_dot
#print axioms localPhysical_eq_physicalFamily_dot
#print axioms literalProfileVector_eq_inline_dot
#print axioms actualOddMaskOperatorBound_of_literalProfileNorm_dot
#print axioms actualOddSquare_from_literalProfileNorm_dot
#print axioms actualOddSquare_from_localStreetRadon_dot
end Flandrin.InverseCutoff
