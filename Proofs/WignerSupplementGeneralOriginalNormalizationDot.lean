module
public import WignerSupplementGeneralPhysicalOperatorDot
public import WignerSupplementGeneralOrbitAbsoluteDot
public import WignerSupplementOddLegRescaleDot

@[expose] public section

/-! Literal unnormalized product kernel of the manuscript, with
the inverse scales and physical Haar coordinates. The normalized
finite sums used for Schur and Radon estimates are exactly these
Bochner integrals, by two actual Lebesgue changes of variables.
The proof works for arbitrary Banach-valued continuous functions,
and for a genuine local function equal to a continuous extension
on the small support square. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph Flandrin.InverseCutoff MeasureTheory Set
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem paperScaledLeg_support_dot {ψ : ℝ → ℂ} {A δ : ℝ}
    (hψ : LocalBump ψ A) (a : ℝ) (hδ : 0 < δ) {x : ℝ}
    (hx : x ∉ Icc (-(2*δ)) (2*δ)) : scaledOddLegDot ψ a δ x = 0 := by
  have hn : x/δ ∉ Icc (-2:ℝ) 2 := by
    intro h
    apply hx
    apply abs_le.mp
    have hb := abs_le.mpr h
    rw [abs_div,abs_of_pos hδ] at hb
    exact (div_le_iff₀ hδ).mp hb
  simp [scaledOddLegDot,hψ.support _ hn]

theorem paperModulatedLeg_support_dot {ψ : ℝ → ℂ} {A : ℝ}
    (hψ : LocalBump ψ A) (a δ : ℝ) {x : ℝ}
    (hx : x ∉ separatedBumpIntervalDot) : paperModulatedBumpDot ψ a δ x = 0 := by
  simp [paperModulatedBumpDot,hψ.support _ hx]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem paperOriginalBox_integrable_dot (F : ℝ × ℝ → E) (hF : Continuous F)
    {ψ χ : ℝ → ℂ} {A δ η : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A)
    (a b : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ =>
      (scaledOddLegDot ψ a δ p.1 * scaledOddLegDot χ b η p.2) • F p)
      (volume.prod volume) := by
  have hψc := hψ.cont
  have hχc := hχ.cont
  have h1 : Continuous (scaledOddLegDot ψ a δ) := by unfold scaledOddLegDot shiftCharacterDot; fun_prop
  have h2 : Continuous (scaledOddLegDot χ b η) := by unfold scaledOddLegDot shiftCharacterDot; fun_prop
  have hc := (((h1.comp continuous_fst).mul (h2.comp continuous_snd)).smul hF)
  rw [← Measure.volume_eq_prod]
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := -(2*δ)) (b := 2*δ)).prod (isCompact_Icc (a := -(2*η)) (b := 2*η)))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by simp [paperScaledLeg_support_dot hψ a hδ hn])
  · by_contra hn
    exact hp (by simp [paperScaledLeg_support_dot hχ b hη hn])

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem paperNormalizedBox_integrable_dot (F : ℝ × ℝ → E) (hF : Continuous F)
    {ψ χ : ℝ → ℂ} {A δ η : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A) (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (paperModulatedBumpDot ψ a δ p.1 * paperModulatedBumpDot χ b η p.2) •
      F (δ*p.1,η*p.2)) (volume.prod volume) := by
  have hψc := hψ.cont
  have hχc := hχ.cont
  have h1 : Continuous (paperModulatedBumpDot ψ a δ) := by unfold paperModulatedBumpDot shiftCharacterDot; fun_prop
  have h2 : Continuous (paperModulatedBumpDot χ b η) := by unfold paperModulatedBumpDot shiftCharacterDot; fun_prop
  have hc := (((h1.comp continuous_fst).mul (h2.comp continuous_snd)).smul
    (hF.comp (show Continuous (fun p : ℝ × ℝ => (δ*p.1,η*p.2)) by fun_prop)))
  rw [← Measure.volume_eq_prod]
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (separatedBumpInterval_compact_dot.prod
    separatedBumpInterval_compact_dot)
  intro p hp
  constructor
  · by_contra hn
    exact hp (by simp [paperModulatedLeg_support_dot hψ a δ hn])
  · by_contra hn
    exact hp (by simp [paperModulatedLeg_support_dot hχ b η hn])

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem paperNestedIntegral_scale_dot (F : ℝ × ℝ → E)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (∫ x : ℝ, ∫ y : ℝ, F (δ*x,η*y)) =
      (δ⁻¹*η⁻¹) • (∫ x : ℝ, ∫ y : ℝ, F (x,y)) := by
  have hy (x : ℝ) :
      (∫ y : ℝ, F (δ*x,η*y)) = η⁻¹ • (∫ y : ℝ, F (δ*x,y)) := by
    rw [Measure.integral_comp_mul_left (fun y : ℝ => F (δ*x,y)) η,
      abs_of_pos (inv_pos.mpr hη)]
  simp_rw [hy,integral_smul]
  rw [Measure.integral_comp_mul_left (fun x : ℝ => ∫ y : ℝ, F (x,y)) δ,
    abs_of_pos (inv_pos.mpr hδ),smul_smul]
  rw [mul_comm η⁻¹ δ⁻¹]

theorem paperSingleBox_original_integral_dot (F : ℝ × ℝ → E) (hF : Continuous F)
    {ψ χ : ℝ → ℂ} {A δ η : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A)
    (a b : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    separatedScaledBoxDot (fun x y => F (x,y))
      (paperModulatedBumpDot ψ a δ) (paperModulatedBumpDot χ b η) δ η =
      ∫ p : ℝ × ℝ, (scaledOddLegDot ψ a δ p.1 * scaledOddLegDot χ b η p.2) • F p := by
  let f := fun p : ℝ × ℝ => (scaledOddLegDot ψ a δ p.1 * scaledOddLegDot χ b η p.2) • F p
  let g := fun p : ℝ × ℝ =>
    (paperModulatedBumpDot ψ a δ p.1 * paperModulatedBumpDot χ b η p.2) • F (δ*p.1,η*p.2)
  let K : ℝ := δ⁻¹*η⁻¹
  have hK : K ≠ 0 := mul_ne_zero (inv_ne_zero hδ.ne') (inv_ne_zero hη.ne')
  have hf : Integrable f (volume.prod volume) :=
    paperOriginalBox_integrable_dot F hF hψ hχ a b hδ hη
  have hg : Integrable g (volume.prod volume) :=
    paperNormalizedBox_integrable_dot F hF hψ hχ a b
  have he (x y : ℝ) : f (δ*x,η*y) = K • g (x,y) := by
    dsimp only [f,g,Prod.fst,Prod.snd,K]
    rw [scaledOddLeg_eval_dot ψ a x hδ,scaledOddLeg_eval_dot χ b y hη,← smul_assoc,Complex.real_smul]
    congr 1
    simp only [paperModulatedBumpDot,normalizedOddLegDot,Complex.ofReal_mul,Complex.ofReal_inv]
    ring
  have hL : (∫ x : ℝ, ∫ y : ℝ, f (δ*x,η*y)) = K • (∫ p, g p ∂(volume.prod volume)) := by
    simp_rw [he,integral_smul]
    rw [integral_prod _ hg]
  have hR := paperNestedIntegral_scale_dot f hδ hη
  change (∫ x : ℝ, ∫ y : ℝ, f (δ*x,η*y)) = K • (∫ x : ℝ, ∫ y : ℝ, f (x,y)) at hR
  have hEq : K • (∫ p, g p ∂(volume.prod volume)) =
      K • (∫ p, f p ∂(volume.prod volume)) := by
    rw [← hL,hR,integral_prod _ hf]
  have hEq' := congrArg (fun x : E => K⁻¹ • x) hEq
  simp only [smul_smul,inv_mul_cancel₀ hK,one_smul] at hEq'
  rw [separatedScaledBox_full_integral_dot _ _ _ _ _
    (fun x hx => paperModulatedLeg_support_dot hψ a δ hx)
    (fun x hx => paperModulatedLeg_support_dot hχ b η hx)]
  rw [Measure.volume_eq_prod]
  exact hEq'

/-- The literal product dyadic kernel in x,y, including both inverse
scales and the common modulation on every selected pair. -/
def paperOriginalArrayKernelDot (s : Finset MaskIndex) (r a b : ℝ)
    (ψ χ : MaskIndex → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ q ∈ s, scaledOddLegDot (ψ q) a (scale r q.1) p.1 *
    scaledOddLegDot (χ q) b (scale r q.2) p.2

def paperNormalizedArrayVectorDot (F : ℝ × ℝ → E)
    (s : Finset MaskIndex) (r a b : ℝ) (ψ χ : MaskIndex → ℝ → ℂ) : E :=
  ∑ p ∈ s, separatedScaledBoxDot (fun x y => F (x,y))
    (paperModulatedBumpDot (ψ p) a (scale r p.1))
    (paperModulatedBumpDot (χ p) b (scale r p.2))
    (separatedDyadicScaleDot r p.1) (separatedDyadicScaleDot r p.2)

theorem paperOriginalArrayKernel_support_dot
    (s : Finset MaskIndex) (r a b A : ℝ) (hr : 0 < r)
    (ψ χ : MaskIndex → ℝ → ℂ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A) (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    {p : ℝ × ℝ} (hp : paperOriginalArrayKernelDot s r a b ψ χ p ≠ 0) :
    |p.1| ≤ 2*r ∧ |p.2| ≤ 2*r := by
  constructor
  · by_contra! hn
    apply hp
    unfold paperOriginalArrayKernelDot
    apply Finset.sum_eq_zero
    intro q hq
    have hδ := scale_pos hr q.1
    have hn' : p.1 ∉ Icc (-(2*scale r q.1)) (2*scale r q.1) := by
      intro h
      have h' := abs_le.mpr h
      linarith [scale_le hr.le q.1]
    rw [paperScaledLeg_support_dot (hψ q hq) a hδ hn',zero_mul]
  · by_contra! hn
    apply hp
    unfold paperOriginalArrayKernelDot
    apply Finset.sum_eq_zero
    intro q hq
    have hη := scale_pos hr q.2
    have hn' : p.2 ∉ Icc (-(2*scale r q.2)) (2*scale r q.2) := by
      intro h
      have h' := abs_le.mpr h
      linarith [scale_le hr.le q.2]
    rw [paperScaledLeg_support_dot (hχ q hq) b hη hn',mul_zero]

theorem paperArrayOriginalNormalization_dot (F : ℝ × ℝ → E) (hF : Continuous F)
    (s : Finset MaskIndex) (r a b A : ℝ) (hr : 0 < r)
    (ψ χ : MaskIndex → ℝ → ℂ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A) (hχ : ∀ p ∈ s, LocalBump (χ p) A) :
    Integrable (fun p => paperOriginalArrayKernelDot s r a b ψ χ p • F p) volume ∧
      paperNormalizedArrayVectorDot F s r a b ψ χ =
        ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • F p := by
  have hi (q : MaskIndex) (hq : q ∈ s) :
      Integrable (fun p : ℝ × ℝ =>
        (scaledOddLegDot (ψ q) a (scale r q.1) p.1 *
         scaledOddLegDot (χ q) b (scale r q.2) p.2) • F p) volume := by
    rw [Measure.volume_eq_prod]
    exact paperOriginalBox_integrable_dot F hF (hψ q hq) (hχ q hq) a b
      (scale_pos hr q.1) (scale_pos hr q.2)
  constructor
  · simp only [paperOriginalArrayKernelDot,Finset.sum_smul]
    exact integrable_finsetSum s hi
  · unfold paperNormalizedArrayVectorDot paperOriginalArrayKernelDot
    simp_rw [Finset.sum_smul]
    rw [integral_finsetSum s hi]
    apply Finset.sum_congr rfl
    intro p hp
    rw [separatedDyadicScale_author_eq_dot,separatedDyadicScale_author_eq_dot]
    exact paperSingleBox_original_integral_dot F hF (hψ p hp) (hχ p hp) a b
      (scale_pos hr p.1) (scale_pos hr p.2)

/-- Equality with a local physical family, using its extension only
to justify Bochner integrability; the result involves the actual
local function only. -/
theorem paperArrayOriginalNormalization_on_dot (F f : ℝ × ℝ → E) (hF : Continuous F)
    (s : Finset MaskIndex) (r a b A : ℝ) (hr : 0 < r)
    (ψ χ : MaskIndex → ℝ → ℂ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A) (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (he : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r → F p = f p) :
    Integrable (fun p => paperOriginalArrayKernelDot s r a b ψ χ p • f p) volume ∧
      paperNormalizedArrayVectorDot f s r a b ψ χ =
        ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • f p := by
  obtain ⟨hi,hNorm⟩ := paperArrayOriginalNormalization_dot F hF s r a b A hr ψ χ hψ hχ
  have hp (p : ℝ × ℝ) :
      paperOriginalArrayKernelDot s r a b ψ χ p • F p =
      paperOriginalArrayKernelDot s r a b ψ χ p • f p := by
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp [hz]
    obtain ⟨h1,h2⟩ := paperOriginalArrayKernel_support_dot s r a b A hr ψ χ hψ hχ hz
    rw [he p h1 h2]
  refine ⟨hi.congr (Filter.Eventually.of_forall hp),?_⟩
  have hSum : paperNormalizedArrayVectorDot F s r a b ψ χ =
      paperNormalizedArrayVectorDot f s r a b ψ χ := by
    unfold paperNormalizedArrayVectorDot
    apply Finset.sum_congr rfl
    intro q hq
    rw [separatedScaledBox_full_integral_dot _ _ _ _ _
      (fun x hx => paperModulatedLeg_support_dot (hψ q hq) a (scale r q.1) hx)
      (fun y hy => paperModulatedLeg_support_dot (hχ q hq) b (scale r q.2) hy),
      separatedScaledBox_full_integral_dot _ _ _ _ _
      (fun x hx => paperModulatedLeg_support_dot (hψ q hq) a (scale r q.1) hx)
      (fun y hy => paperModulatedLeg_support_dot (hχ q hq) b (scale r q.2) hy)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hx : p.1 ∈ separatedBumpIntervalDot
    · by_cases hy : p.2 ∈ separatedBumpIntervalDot
      · rw [he _ (separatedScaled_abs_le_dot (separatedDyadicScale_nonneg_dot hr.le q.1)
          (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr.le q.1) (by norm_num)) hx)
          (separatedScaled_abs_le_dot (separatedDyadicScale_nonneg_dot hr.le q.2)
          (mul_le_mul_of_nonneg_left (separatedDyadicScale_le_dot hr.le q.2) (by norm_num)) hy)]
      · simp [paperModulatedLeg_support_dot (hχ q hq) b (scale r q.2) hy]
    · simp [paperModulatedLeg_support_dot (hψ q hq) a (scale r q.1) hx]
  rw [←hSum,hNorm]
  exact integral_congr_ae (Filter.Eventually.of_forall hp)

#print axioms paperScaledLeg_support_dot
#print axioms paperOriginalBox_integrable_dot
#print axioms paperNormalizedBox_integrable_dot
#print axioms paperNestedIntegral_scale_dot
#print axioms paperSingleBox_original_integral_dot
#print axioms paperOriginalArrayKernel_support_dot
#print axioms paperArrayOriginalNormalization_dot
#print axioms paperArrayOriginalNormalization_on_dot
end Wigner.SupplementPV
