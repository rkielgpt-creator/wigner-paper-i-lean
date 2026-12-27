module
public import WignerSupplementOpposingLiteralMaskWeylDot
public import ShearVacuumOddReduction
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Literal rescaling of one finite odd dyadic pair. Both
unscaled and normalized product forms are absolutely integrable
for the given Schwartz vectors and compact profiles. The factors
δ⁻¹ and η⁻¹ cancel the actual Haar changes of variables. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology ComplexInnerProductSpace

def normalizedOddLegDot (ψ : ℝ → ℂ) (a δ t : ℝ) : ℂ :=
  ψ t * shiftCharacterDot (a*δ) t

def scaledOddLegDot (ψ : ℝ → ℂ) (a δ x : ℝ) : ℂ :=
  (δ:ℂ)⁻¹ * ψ (x/δ) * shiftCharacterDot a x

theorem localOddBump_integrable_dot {ψ : ℝ → ℂ} {A : ℝ}
    (hψ : LocalBump ψ A) : Integrable ψ volume := by
  apply hψ.cont.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun t ht => by
      by_contra hn
      exact ht (hψ.support t hn))

theorem normalizedOddLeg_integrable_dot {ψ : ℝ → ℂ} {A : ℝ}
    (hψ : LocalBump ψ A) (a δ : ℝ) :
    Integrable (normalizedOddLegDot ψ a δ) volume := by
  have hc : Continuous (normalizedOddLegDot ψ a δ) :=
    hψ.cont.mul (by unfold shiftCharacterDot; fun_prop)
  apply (localOddBump_integrable_dot hψ).norm.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [normalizedOddLegDot,norm_mul,shiftCharacter_norm_dot,mul_one]

theorem scaledOddLeg_integrable_dot {ψ : ℝ → ℂ} {A : ℝ}
    (hψ : LocalBump ψ A) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (scaledOddLegDot ψ a δ) volume := by
  have hbase : Integrable (fun x : ℝ => ψ (x/δ)) volume := by
    simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
      (localOddBump_integrable_dot hψ).comp_smul (inv_ne_zero hδ.ne')
  have hc : Continuous (scaledOddLegDot ψ a δ) := by
    unfold scaledOddLegDot shiftCharacterDot
    have h := hψ.cont
    fun_prop
  apply (hbase.const_mul (δ:ℂ)⁻¹).norm.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [scaledOddLegDot,norm_mul,shiftCharacter_norm_dot,mul_one]

theorem scaledOddLeg_eval_dot (ψ : ℝ → ℂ) (a t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    scaledOddLegDot ψ a δ (δ*t) =
      (δ:ℂ)⁻¹ * normalizedOddLegDot ψ a δ t := by
  have h : δ*t/δ = t := by field_simp [hδ.ne']
  unfold scaledOddLegDot normalizedOddLegDot shiftCharacterDot
  rw [h,show a*(δ*t)=(a*δ)*t by ring]
  ring

/-- Integral of the normalized independent pair at its true
physical scales δ and η. -/
def normalizedOddPairDot {d : ℕ} (ε : ℝ) (ψ χ : ℝ → ℂ)
    (a b δ η : ℝ) (u v : PhysicalH d) : ℂ :=
  ∫ p : ℝ × ℝ, normalizedOddLegDot ψ a δ p.1 *
    normalizedOddLegDot χ b η p.2 *
    undampedForm ε (δ*p.1,η*p.2) u v

theorem normalizedOddPair_integrable_dot {d : ℕ} (ε : ℝ)
    {ψ χ : ℝ → ℂ} {A : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A)
    (a b δ η : ℝ) (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    Integrable (fun p : ℝ × ℝ => normalizedOddLegDot ψ a δ p.1 *
      normalizedOddLegDot χ b η p.2 *
      undampedForm ε (δ*p.1,η*p.2) u v) (volume.prod volume) := by
  let C := ∫ z, ‖wignerPhase u v z‖ ∂phaseVolume d
  have hf := normalizedOddLeg_integrable_dot hψ a δ
  have hg := normalizedOddLeg_integrable_dot hχ b η
  have hmap : Measurable (fun p : ℝ × ℝ => (δ*p.1,η*p.2)) := by fun_prop
  apply ((hf.norm.mul_prod hg.norm).mul_const C).mono'
  · exact (hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd).mul
      ((undampedForm_meas ε u v).comp_measurable hmap).aestronglyMeasurable
  · filter_upwards with p
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (undampedForm_bound ε hu hv _) (by positivity)

/-- Scalar two-coordinate rescaling in the iterated integral;
there is no assumption on F because this is the exact Haar
scaling law for the total Bochner integral. -/
theorem oddNestedIntegral_scale_dot (F : ℝ × ℝ → ℂ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    (∫ x : ℝ, ∫ y : ℝ, F (δ*x,η*y)) =
      ((δ:ℂ)⁻¹*(η:ℂ)⁻¹) * (∫ x : ℝ, ∫ y : ℝ, F (x,y)) := by
  have hy (x : ℝ) :
      (∫ y : ℝ, F (δ*x,η*y)) =
        (η:ℂ)⁻¹ * (∫ y : ℝ, F (δ*x,y)) := by
    rw [Measure.integral_comp_mul_left (fun y : ℝ => F (δ*x,y)) η,
      abs_of_pos (inv_pos.mpr hη),Complex.real_smul,Complex.ofReal_inv]
  simp_rw [hy,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun x : ℝ => ∫ y : ℝ, F (x,y)) δ,
    abs_of_pos (inv_pos.mpr hδ),Complex.real_smul,Complex.ofReal_inv]
  ring

theorem normalizedOddPair_rescale_dot {d : ℕ} (ε : ℝ)
    {ψ χ : ℝ → ℂ} {A : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A)
    (a b : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    pairing ε u v (scaledOddLegDot ψ a δ) (scaledOddLegDot χ b η) =
      normalizedOddPairDot ε ψ χ a b δ η u v := by
  let F : ℝ × ℝ → ℂ := fun p =>
    scaledOddLegDot ψ a δ p.1 * scaledOddLegDot χ b η p.2 * undampedForm ε p u v
  let G : ℝ × ℝ → ℂ := fun p =>
    normalizedOddLegDot ψ a δ p.1 * normalizedOddLegDot χ b η p.2 *
      undampedForm ε (δ*p.1,η*p.2) u v
  let K : ℂ := (δ:ℂ)⁻¹*(η:ℂ)⁻¹
  have hK : K ≠ 0 := mul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr hδ.ne'))
    (inv_ne_zero (ofReal_ne_zero.mpr hη.ne'))
  have hF : Integrable F (volume.prod volume) :=
    pair_integrable ε hu hv (scaledOddLeg_integrable_dot hψ a hδ)
      (scaledOddLeg_integrable_dot hχ b hη)
  have hG : Integrable G (volume.prod volume) :=
    normalizedOddPair_integrable_dot ε hψ hχ a b δ η u v hu hv
  have he (x y : ℝ) : F (δ*x,η*y) = K * G (x,y) := by
    dsimp only [F,G,K,Prod.fst,Prod.snd]
    rw [scaledOddLeg_eval_dot ψ a x hδ,scaledOddLeg_eval_dot χ b y hη]
    ring
  have hL : (∫ x : ℝ, ∫ y : ℝ, F (δ*x,η*y)) = K * (∫ p, G p ∂(volume.prod volume)) := by
    simp_rw [he,integral_const_mul]
    rw [integral_prod _ hG]
  have hR := oddNestedIntegral_scale_dot F hδ hη
  change (∫ x : ℝ, ∫ y : ℝ, F (δ*x,η*y)) = K * (∫ x : ℝ, ∫ y : ℝ, F (x,y)) at hR
  apply mul_left_cancel₀ hK
  change K * (∫ p, F p) = K * (∫ p, G p)
  rw [Measure.volume_eq_prod,integral_prod _ hF,← hR,hL]

/-- Swapping the two actual opposing frequencies is exactly
epsilon reflection. This is an identity of the undamped
physical symbol, not an assumed symmetry of a vector integral. -/
theorem undampedForm_flip_dot {d : ℕ} (ε : ℝ) (p : ℝ × ℝ)
    (u v : PhysicalH d) :
    undampedForm ε p u v = undampedForm (-ε) (p.2,p.1) u v := by
  unfold undampedForm
  rw [angularChange_apply,angularChange_apply]
  have hB : paperB (-ε) = paperB ε := by unfold paperB; ring
  rw [hB,show 2*Real.pi*(p.2+p.1) = 2*Real.pi*(p.1+p.2) by ring,
    show 2*Real.pi*(-ε)*(p.2-p.1) = 2*Real.pi*ε*(p.1-p.2) by ring]

theorem normalizedOddPair_flip_dot {d : ℕ} (ε : ℝ)
    {ψ χ : ℝ → ℂ} {A : ℝ} (hψ : LocalBump ψ A) (hχ : LocalBump χ A)
    (a b δ η : ℝ) (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    normalizedOddPairDot ε ψ χ a b δ η u v =
      normalizedOddPairDot (-ε) χ ψ b a η δ u v := by
  unfold normalizedOddPairDot
  rw [Measure.volume_eq_prod,
    integral_prod _ (normalizedOddPair_integrable_dot ε hψ hχ a b δ η u v hu hv),
    integral_prod_symm _ (normalizedOddPair_integrable_dot (-ε) hχ hψ b a η δ u v hu hv)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [undampedForm_flip_dot ε (δ*x,η*y) u v]
  ring

#print axioms normalizedOddLeg_integrable_dot
#print axioms scaledOddLeg_integrable_dot
#print axioms normalizedOddPair_integrable_dot
#print axioms oddNestedIntegral_scale_dot
#print axioms normalizedOddPair_rescale_dot
#print axioms undampedForm_flip_dot
#print axioms normalizedOddPair_flip_dot
end Flandrin.InverseCutoff
