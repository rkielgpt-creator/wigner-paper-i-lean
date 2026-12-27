module
public import WignerSteinStreetAmbientRightActionDot
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
/-! A bounded continuous ambient extension of every actual L²
matrix coefficient, followed by a genuine globally bounded smooth
approximation on any fixed compact parameter-word image. The extension
is the identity on determinant-one matrices, obtained by positive
determinant normalization and a cutoff away from singular matrices.
No density of group smooth coefficients is assumed. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix MeasureTheory Set Filter Metric
open scoped Matrix Matrix.Norms.Operator ENNReal InnerProductSpace Topology ContDiff

abbrev AmbientPositiveDot := {G : Aug // 0<G.1.det}

def ambientNormalizeDot (G : AmbientPositiveDot) : AmbientUnitDot :=
  ⟨((Real.sqrt (G.1.1.det))⁻¹ • G.1.1,G.1.2),by
    change ((Real.sqrt (G.1.1.det))⁻¹ • G.1.1).det=1
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin,inv_pow,Real.sq_sqrt G.2.le]
    exact inv_mul_cancel₀ G.2.ne'⟩

theorem ambientNormalize_continuous_dot : Continuous ambientNormalizeDot := by
  have hdet : Continuous (fun G : AmbientPositiveDot => G.1.1.det) :=
    (continuous_fst.comp continuous_subtype_val).matrix_det
  have hscale := (Real.continuous_sqrt.comp hdet).inv₀
    (fun G => (Real.sqrt_pos.2 G.2).ne')
  apply Continuous.subtype_mk
  exact (hscale.smul (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

theorem ambientNormalize_unit_dot (G : AmbientUnitDot) :
    ambientNormalizeDot ⟨G.1,by rw [G.2]; exact one_pos⟩=G := by
  apply Subtype.ext
  simp [ambientNormalizeDot,G.2]

def ambientDetCutoffDot (t : ℝ) : ℝ := max 0 (min 1 (2*t-1))

theorem ambientDetCutoff_continuous_dot : Continuous ambientDetCutoffDot := by
  unfold ambientDetCutoffDot
  fun_prop

theorem ambientDetCutoff_nonneg_dot (t : ℝ) : 0≤ambientDetCutoffDot t := le_max_left _ _
theorem ambientDetCutoff_le_one_dot (t : ℝ) : ambientDetCutoffDot t≤1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem ambientDetCutoff_zero_dot {t : ℝ} (ht : t≤1/2) : ambientDetCutoffDot t=0 := by
  unfold ambientDetCutoffDot
  exact max_eq_left (min_le_right _ _ |>.trans (by linarith))

theorem ambientDetCutoff_one_dot : ambientDetCutoffDot 1=1 := by norm_num [ambientDetCutoffDot]

def ambientCoefficientDot (v u : AmbientL2Dot) (G : AmbientUnitDot) : ℂ :=
  ⟪v,ambientRightCLMDot G u⟫_ℂ

theorem ambientCoefficient_continuous_dot (v u : AmbientL2Dot) :
    Continuous (ambientCoefficientDot v u) :=
  continuous_const.inner (ambientRightCLM_continuous_dot u)

theorem ambientCoefficient_bound_dot (v u : AmbientL2Dot) (G : AmbientUnitDot) :
    ‖ambientCoefficientDot v u G‖≤‖v‖*‖u‖ := by
  unfold ambientCoefficientDot
  exact (norm_inner_le_norm _ _).trans_eq (by rw [ambientRightCLM_norm_apply_dot])

def ambientCoefficientExtensionDot (v u : AmbientL2Dot) (G : Aug) : ℂ :=
  if h : 0<G.1.det then
    (ambientDetCutoffDot G.1.det : ℂ)*ambientCoefficientDot v u (ambientNormalizeDot ⟨G,h⟩)
  else 0

theorem ambientCoefficientExtension_unit_dot (v u : AmbientL2Dot) (G : AmbientUnitDot) :
    ambientCoefficientExtensionDot v u G.1=ambientCoefficientDot v u G := by
  have h : 0<G.1.1.det := by rw [G.2]; exact one_pos
  simp [ambientCoefficientExtensionDot,h,G.2,ambientDetCutoff_one_dot,ambientNormalize_unit_dot]

theorem ambientCoefficientExtension_bound_dot (v u : AmbientL2Dot) (G : Aug) :
    ‖ambientCoefficientExtensionDot v u G‖≤‖v‖*‖u‖ := by
  unfold ambientCoefficientExtensionDot
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ambientDetCutoff_nonneg_dot _)]
    calc
      _≤1*(‖v‖*‖u‖) :=
        mul_le_mul (ambientDetCutoff_le_one_dot _)
          (ambientCoefficient_bound_dot v u _) (norm_nonneg _) zero_le_one
      _=_ := one_mul _
  · simpa using mul_nonneg (norm_nonneg v) (norm_nonneg u)

theorem ambientCoefficientExtension_zero_dot (v u : AmbientL2Dot)
    (G : Aug) (hG : G.1.det≤1/2) : ambientCoefficientExtensionDot v u G=0 := by
  unfold ambientCoefficientExtensionDot
  split
  · simp [ambientDetCutoff_zero_dot hG]
  · rfl

theorem ambientCoefficientExtension_continuous_dot (v u : AmbientL2Dot) :
    Continuous (ambientCoefficientExtensionDot v u) := by
  have hdet : Continuous (fun G : Aug=>G.1.det) := (continuous_fst : Continuous (fun G : Aug=>G.1)).matrix_det
  let S : Set Aug := {G | 0<G.1.det}
  have hS : IsOpen S := isOpen_lt continuous_const hdet
  have hOn : ContinuousOn (ambientCoefficientExtensionDot v u) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun G : AmbientPositiveDot =>
        (ambientDetCutoffDot G.1.1.det : ℂ)) :=
      Complex.continuous_ofReal.comp (ambientDetCutoff_continuous_dot.comp
        (hdet.comp continuous_subtype_val))
    have h2 : Continuous (fun G : AmbientPositiveDot =>
        ambientCoefficientDot v u (ambientNormalizeDot G)) :=
      (ambientCoefficient_continuous_dot v u).comp ambientNormalize_continuous_dot
    convert h1.mul h2 using 1
    funext G
    exact dif_pos G.2
  apply continuous_iff_continuousAt.mpr
  intro G
  by_cases hG : 0<G.1.det
  · exact hOn.continuousAt (hS.mem_nhds hG)
  · have hN : {H : Aug | H.1.det < 1/2}∈𝓝 G :=
      (isOpen_lt hdet continuous_const).mem_nhds (by dsimp; linarith)
    apply (continuous_const : Continuous (fun _ : Aug=>(0:ℂ))).continuousAt.congr
    filter_upwards [hN] with H hH
    exact (ambientCoefficientExtension_zero_dot v u H hH.le).symm

/-- Smooth approximation with a global bound, *not* just a local
approximation bound. The factor three is harmless in all AO estimates
and independent of the compact set and approximation tolerance. -/
theorem boundedContinuous_smoothApprox_compact_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E→ℂ} (hF : Continuous F) {M : ℝ} (hM : 0≤M)
    (hB : ∀ x,‖F x‖≤M) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0<ε) :
    ∃ g : E→ℂ,ContDiff ℝ ∞ g ∧ (∀ x,‖g x‖≤3*M) ∧
      ∀ x∈K,‖g x-F x‖≤ε := by
  have hUC := (hK.cthickening (r:=1)).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hδB⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let η:=min 1 δ
  have hη : 0<η := lt_min one_pos hδ
  obtain ⟨g,hg,hd⟩ := hF.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hη
  refine ⟨g,hg,?_,?_⟩
  · intro x
    have hC : dist (g x) (F x)≤2*M := hd x _ (fun y _=>by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hB y,hB x]))
    rw [dist_eq_norm] at hC
    calc
      ‖g x‖=‖(g x-F x)+F x‖ := by rw [sub_add_cancel]
      _≤‖g x-F x‖+‖F x‖ := norm_add_le _ _
      _≤3*M := by linarith [hB x]
  · intro x hx
    rw [←dist_eq_norm]
    apply hd x ε
    intro y hy
    have hxy : dist y x<η := hy
    have hyK : y∈cthickening 1 K :=
      mem_cthickening_of_dist_le y x 1 K hx (hxy.le.trans (min_le_left _ _))
    have hxK : x∈cthickening 1 K :=
      mem_cthickening_of_dist_le x x 1 K hx (by simp)
    exact (hδB y hyK x hxK (hxy.trans_le (min_le_right _ _))).le

#print axioms ambientNormalize_continuous_dot
#print axioms ambientCoefficientExtension_bound_dot
#print axioms ambientCoefficientExtension_continuous_dot
#print axioms boundedContinuous_smoothApprox_compact_dot
end WignerPaperISteinStreet
