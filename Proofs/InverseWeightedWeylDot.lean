module
public import Forms
public import FiniteWeyl
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! Paper I supplement §4.1 actual complex integrable symbols. Weighted
Weyl quantization is constructed by the same Riesz argument as the
original `finite_physical_cut_operator`, but an arbitrary complex L¹
symbol need not yield a self-adjoint operator. This proof retains the
literal physical Wigner form, its normalization, and the actual L¹ to
operator-norm continuity used in inverse cutoff convergence. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter Set Finset
open scoped ComplexInnerProductSpace ComplexConjugate Topology

abbrev Operator (d : ℕ) := PhysicalH d →L[ℂ] PhysicalH d

def weightedForm {d : ℕ} (m : PhaseX d → ℂ) (F G : PhysicalH d) : ℂ :=
  ∫ z, m z * wignerPhase F G z ∂phaseVolume d

def symbolCost {d : ℕ} (m : PhaseX d → ℂ) : ℝ :=
  Real.pi⁻¹^d * ∫ z, ‖m z‖ ∂phaseVolume d

theorem symbolCost_nonneg {d : ℕ} (m : PhaseX d → ℂ) : 0 ≤ symbolCost m := by
  unfold symbolCost
  exact mul_nonneg (by positivity) (integral_nonneg fun z => norm_nonneg _)

theorem weightedIntegrable {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F G : PhysicalH d) : Integrable (fun z => m z * wignerPhase F G z) (phaseVolume d) := by
  refine (hm.norm.mul_const (Real.pi⁻¹^d*(‖G‖*‖F‖))).mono'
    (hm.aestronglyMeasurable.mul (wignerPhase_meas F G).aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (wigner_cross_bound F G (qCoord z) (pCoord z)) (norm_nonneg _)

theorem weightedForm_bound {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F G : PhysicalH d) : ‖weightedForm m F G‖ ≤ symbolCost m * ‖F‖ * ‖G‖ := by
  unfold weightedForm symbolCost
  refine (norm_integral_le_of_norm_le (hm.norm.mul_const (Real.pi⁻¹^d*(‖G‖*‖F‖))) ?_).trans_eq ?_
  · exact ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (wigner_cross_bound F G (qCoord z) (pCoord z)) (norm_nonneg _)
  · rw [integral_mul_const]
    ring

theorem weightedForm_addL {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F J G : PhysicalH d) :
    weightedForm m (F+J) G = weightedForm m F G + weightedForm m J G := by
  unfold weightedForm
  rw [← integral_add (weightedIntegrable hm F G) (weightedIntegrable hm J G)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [literalHilbert, inner_add_right, mul_add]

theorem weightedForm_addR {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F G J : PhysicalH d) :
    weightedForm m F (G+J) = weightedForm m F G + weightedForm m F J := by
  unfold weightedForm
  rw [← integral_add (weightedIntegrable hm F G) (weightedIntegrable hm F J)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [literalHilbert, map_add, inner_add_left, mul_add]

theorem weightedForm_smulL {d : ℕ} (m : PhaseX d → ℂ) (c : ℂ) (F G : PhysicalH d) :
    weightedForm m (c • F) G = c * weightedForm m F G := by
  unfold weightedForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [literalHilbert, inner_smul_right]; ring

theorem weightedForm_smulR {d : ℕ} (m : PhaseX d → ℂ) (c : ℂ) (F G : PhysicalH d) :
    weightedForm m F (c • G) = conj c * weightedForm m F G := by
  unfold weightedForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [literalHilbert,map_smul,inner_smul_left]; ring

theorem weightedForm_sub_symbol {d : ℕ} {m n : PhaseX d → ℂ}
    (hm : Integrable m (phaseVolume d)) (hn : Integrable n (phaseVolume d)) (F G : PhysicalH d) :
    weightedForm (m-n) F G = weightedForm m F G-weightedForm n F G := by
  unfold weightedForm
  rw [← integral_sub (weightedIntegrable hm F G) (weightedIntegrable hn F G)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [Pi.sub_apply, sub_mul]

/-- Riesz convention: the conjugate of the physical Wigner form is
antilinear in the ket and linear in the bra; this retains complex
symbols instead of silently replacing them by their real parts. -/
def weightedBilin {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d)) :
    PhysicalH d →L⋆[ℂ] PhysicalH d →L[ℂ] ℂ :=
  let B : PhysicalH d →ₗ⋆[ℂ] PhysicalH d →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => conj (weightedForm m f g))
      (fun f j g => by rw [weightedForm_addL hm]; simp only [map_add])
      (fun c f g => by rw [weightedForm_smulL]; simp only [map_mul]; rfl)
      (fun f g j => by rw [weightedForm_addR hm]; simp only [map_add])
      (fun c f g => by rw [weightedForm_smulR]; simp only [map_mul, Complex.conj_conj]; rfl)
  B.mkContinuous₂ (symbolCost m) (fun f g => by
    change ‖conj (weightedForm m f g)‖ ≤ symbolCost m * ‖f‖ * ‖g‖
    rw [Complex.norm_conj]
    exact weightedForm_bound hm f g)

def weightedWeyl {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d)) : Operator d :=
  InnerProductSpace.continuousLinearMapOfBilin (weightedBilin m hm)

theorem weightedWeyl_pair_conj {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d))
    (F G : PhysicalH d) : ⟪weightedWeyl m hm F,G⟫ = conj (weightedForm m F G) := by
  exact InnerProductSpace.continuousLinearMapOfBilin_apply (weightedBilin m hm) F G

theorem weightedWeyl_pair {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d))
    (F G : PhysicalH d) : ⟪G,weightedWeyl m hm F⟫ = weightedForm m F G := by
  have h := congrArg conj (weightedWeyl_pair_conj m hm F G)
  simpa only [inner_conj_symm, Complex.conj_conj] using h

theorem weightedWeyl_bound {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d)) :
    ‖weightedWeyl m hm‖ ≤ symbolCost m := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (symbolCost_nonneg m) ?_
  intro F G hF hG
  rw [weightedWeyl_pair_conj m hm F G, RCLike.conj_re]
  have h := weightedForm_bound hm F G
  rw [hF,hG,mul_one,mul_one] at h
  exact (Complex.re_le_norm _).trans h

theorem weightedWeyl_sub {d : ℕ} {m n : PhaseX d → ℂ}
    (hm : Integrable m (phaseVolume d)) (hn : Integrable n (phaseVolume d)) :
    weightedWeyl (m-n) (hm.sub hn) = weightedWeyl m hm - weightedWeyl n hn := by
  apply ContinuousLinearMap.ext
  intro F
  apply ext_inner_left ℂ
  intro G
  change ⟪G,weightedWeyl (m-n) (hm.sub hn) F⟫ = ⟪G,weightedWeyl m hm F - weightedWeyl n hn F⟫
  rw [weightedWeyl_pair, inner_sub_right,
    weightedWeyl_pair, weightedWeyl_pair, weightedForm_sub_symbol hm hn]

theorem weightedWeyl_dist_bound {d : ℕ} {m n : PhaseX d → ℂ}
    (hm : Integrable m (phaseVolume d)) (hn : Integrable n (phaseVolume d)) :
    dist (weightedWeyl m hm) (weightedWeyl n hn) ≤ symbolCost (m-n) := by
  rw [dist_eq_norm, ← weightedWeyl_sub hm hn]
  exact weightedWeyl_bound (m-n) (hm.sub hn)

/-- Dominated convergence of actual L¹ symbols implies operator-norm
convergence of their actual Weyl quantizations. The source is not a
surrogate scalar comparison or an assumed operator limit. -/
theorem weightedWeyl_tendsto {d : ℕ} {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (m : ι → PhaseX d → ℂ) (q : PhaseX d → ℂ) (hm : ∀ i, Integrable (m i) (phaseVolume d))
    (hq : Integrable q (phaseVolume d)) (B : PhaseX d → ℝ) (hB : Integrable B (phaseVolume d))
    (hbound : ∀ i, ∀ᵐ z ∂phaseVolume d, ‖m i z‖ ≤ B z)
    (hlim : ∀ᵐ z ∂phaseVolume d, Tendsto (fun i => m i z) l (𝓝 (q z))) :
    Tendsto (fun i => weightedWeyl (m i) (hm i)) l (𝓝 (weightedWeyl q hq)) := by
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun z => ‖m i z - q z‖) (phaseVolume d) :=
    Eventually.of_forall fun i => ((hm i).aestronglyMeasurable.sub hq.aestronglyMeasurable).norm
  have hb : ∀ᶠ i in l, ∀ᵐ z ∂phaseVolume d, ‖(‖m i z - q z‖ : ℝ)‖ ≤ B z + ‖q z‖ := by
    exact Eventually.of_forall fun i => (hbound i).mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_left hz _)
  have hpoint : ∀ᵐ z ∂phaseVolume d, Tendsto (fun i => ‖m i z - q z‖) l (𝓝 (0:ℝ)) := by
    filter_upwards [hlim] with z hz
    simpa only [sub_self, norm_zero] using (hz.sub (tendsto_const_nhds (x:=q z))).norm
  have hc := tendsto_integral_filter_of_dominated_convergence
    (fun z => B z + ‖q z‖) hmeas hb (hB.add hq.norm) hpoint
  have hc' : Tendsto (fun i => symbolCost (m i-q)) l (𝓝 (0:ℝ)) := by
    simpa only [symbolCost,Pi.sub_apply,integral_zero,mul_zero] using
      ((tendsto_const_nhds (x := Real.pi⁻¹^d)).mul hc)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => weightedWeyl_dist_bound (hm i) hq) hc'

/-- The indicator symbol recovers the manuscript's original physical
cut operator, with the correct integral on the given finite-volume
region. The representation predicate is the existing `representsCut`. -/
theorem weightedWeyl_indicator {d : ℕ} (E : Set (PhaseX d)) (hE : MeasurableSet E)
    [IsFiniteMeasure ((phaseVolume d).restrict E)] :
    ∃ (hI : Integrable (E.indicator (fun _ : PhaseX d => (1:ℂ))) (phaseVolume d)),
      representsCut E (weightedWeyl _ hI) := by
  have hI : Integrable (E.indicator (fun _ : PhaseX d => (1:ℂ))) (phaseVolume d) :=
    (integrable_indicator_iff hE).mpr (integrable_const (1:ℂ))
  refine ⟨hI, ?_⟩
  intro F G _
  rw [weightedWeyl_pair, weightedForm]
  have he : (fun z => E.indicator (fun _ : PhaseX d => (1:ℂ)) z * wignerPhase F G z) =
      E.indicator (wignerPhase F G) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  rw [he, integral_indicator hE]

#print axioms weightedWeyl_pair
#print axioms weightedWeyl_bound
#print axioms weightedWeyl_dist_bound
#print axioms weightedWeyl_tendsto
#print axioms weightedWeyl_indicator
end Flandrin.InverseCutoff
