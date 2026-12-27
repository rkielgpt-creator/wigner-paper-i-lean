module
public import WignerSupplementGeneralPackedArrayDot
public import ShearVacuumPhysicalBands

@[expose] public section

/-! General input-band plus separated-band Schur assembly for a
single ordering of an arbitrary finite pair-indexed dyadic mask.
The only missing analytic input is GeneralSpScalarInputDot.
All geometry is selected before the bump budgets, and no
specialization to the actual Cauchy profiles is used. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Flandrin.InverseCutoff Matrix MeasureTheory Set Filter Metric
open scoped Matrix.Norms.Operator ComplexInnerProductSpace Topology

theorem paperIntegratedCost_mono_dot {r R A : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ R) (hA : 0 ≤ A) :
    separatedIntegratedCostDot r (8*A) (8*A) (48*A) (48*A) ≤
      separatedIntegratedCostDot R (8*A) (8*A) (48*A) (48*A) := by
  have h : 2*r*(8*A) ≤ 2*R*(8*A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrr (by norm_num)) (by positivity)
  have h₁ : 0 ≤ 2*r*(8*A) := by positivity
  have h₂ : 0 ≤ 2*R*(8*A) := h₁.trans h
  unfold separatedIntegratedCostDot
  exact add_le_add (add_le_add (mul_le_mul h h h₁ h₂)
    (mul_le_mul_of_nonneg_right h (by positivity))) (mul_le_mul_of_nonneg_left h (by positivity))

theorem general_ordered_physical_mask_norm_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hscalar : GeneralSpScalarInputDot P Q) :
    ∃ (r₀ : ℝ) (U : LocalFamily d), 0 < r₀ ∧
      ∃ hU : ∀ v : PhysicalH d, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v),
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ →
        U p.1 p.2 = physicalPair P Q p.1 p.2) ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
        (hψ : ∀ p ∈ s, PaperDyadicBumpDot J (ψ p))
        (hχ : ∀ p ∈ s, PaperDyadicBumpDot J (χ p)),
      ∀ a b : ℝ,
      ‖finiteLocalMaskCLMDot U s ψ χ (paperDyadicBudgetDot J) a b r hU
        (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)‖ ≤ M := by
  have hp' : P.IsSymm := hp.isHermitian.isSymm
  have hq' : Q.IsSymm := hq.isHermitian.isSymm
  obtain ⟨r₁,hr₁,hBand⟩ := general_ordered_input_band_dot hd hp hq' hscalar
  obtain ⟨t,C,c,ht,hC,hc,hSep⟩ := physical_separated hp' hq'
  obtain ⟨U,hU,he⟩ := physical_extension hd hp' hq'
  obtain ⟨u,hu,hExt⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let r₀ := min r₁ (min (u/2) (t/4))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hExt' (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r₀) (hy : |p.2| ≤ 2*r₀) :
      U p.1 p.2 = physicalPair P Q p.1 p.2 := by
    apply hExt (x := p)
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have hrU : r₀ ≤ u/2 := (min_le_right _ _).trans (min_le_left _ _)
    exact (max_le hx hy).trans (by linarith)
  have hBall : separatedLocalSquareDot (t/2) ⊆ Metric.ball (0:ℝ × ℝ) t := by
    intro p hp
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)) (by linarith)
  refine ⟨r₀,U,hr₀,hU,hExt',?_⟩
  intro J
  obtain ⟨B,hB,hBand'⟩ := hBand J
  let A := paperDyadicBudgetDot J
  have hA : 0 ≤ A := paperDyadicBudget_nonneg_dot J
  let K := C*separatedIntegratedCostDot r₀ (8*A) (8*A) (48*A) (48*A)
  have hK : 0 ≤ K := mul_nonneg hC (separatedIntegratedCost_nonneg_dot hr₀.le
    (by positivity) (by positivity) (by positivity) (by positivity))
  refine ⟨max (blockCost B K c) 0,le_max_right _ _,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  have hrBand : r ≤ r₁ := hrr.trans (min_le_left _ _)
  have hrSep : 2*r ≤ t/2 := by
    have hrT : r₀ ≤ t/4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hEq (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r) (hy : |p.2| ≤ 2*r) :
      U p.1 p.2 = physicalPair P Q p.1 p.2 :=
    hExt' p (by linarith) (by linarith)
  let F := finiteLocalMaskCLMDot U s ψ χ A a b r hU
    (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)
  have hF (v : PhysicalH d) :
      F v = ∑ p ∈ s, bandPiece (physicalPair P Q) v ψ χ a b r p := by
    dsimp only [F]
    rw [finiteLocalMaskCLM_bandPiece_dot]
    exact Finset.sum_congr rfl (fun p hp => bandPiece_eq_on hr
      (fun x y hx hy => hEq (x,y) hx hy) v ψ χ a b p
      (hψ p hp).localBump (hχ p hp).localBump)
  have hInput (i : ℕ) (v : PhysicalH d) (hv : Band ((2:ℝ)^i) v) : ‖F v‖ ≤ B*‖v‖ := by
    by_cases hz : v = 0
    · simp [hz]
    let z : ℂ := (‖v‖:ℂ)⁻¹
    have hn : ‖z • v‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
    have hh := hBand' r ((2:ℝ)^i) (z • v) hr hrBand (by positivity)
      hn.le (hv.scalar z) a b s ψ χ hψ hχ
    rw [← hF,map_smul,norm_smul,show ‖z‖ = ‖v‖⁻¹ by
      rw [show z = (‖v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,norm_norm],
      inv_mul_le_iff₀ (norm_pos_iff.mpr hz),mul_comm] at hh
    exact hh
  have hFar (i j : ℕ) (v w : PhysicalH d)
      (hv : Band ((2:ℝ)^i) v) (hw : Band ((2:ℝ)^j) w)
      (hsep : 8*min ((2:ℝ)^i) ((2:ℝ)^j) ≤ max ((2:ℝ)^i) ((2:ℝ)^j)) :
      ‖⟪v,F w⟫‖ ≤ K*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖w‖) := by
    let f := fun p => ⟪v,localPhysical P Q p w⟫
    let D := C*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖w‖)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hzero : f 0 = 0 := by
      dsimp [f]
      rw [localPhysical_id,ContinuousLinearMap.id_apply]
      exact separatedBand_origin_zero_dot i j v w hv hw hsep
    have hf : ∀ p ∈ separatedLocalSquareDot (t/2), ContDiffAt ℝ 2 f p :=
      fun p hp => ((hSep i j v w hv hw hsep).1 p (hBall hp)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hBall hp))
    have hpt : ∀ p ∈ separatedLocalSquareDot (t/2), ∀ α : Fin 4, ‖coherentDerivativeDot α f p‖ ≤ D :=
      fun p hp α => (hSep i j v w hv hw hsep).2 p (hBall hp) α
    have hψ' : ∀ p ∈ absoluteOrderedMaskDot s, CancellingBump ((ψ ∘ gapIndex) p) A := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simpa only [Function.comp_apply,paperGapIndex_absolute_dot] using (hψ q hq).cancellingBump
    have hχ' : ∀ p ∈ absoluteOrderedMaskDot s, CancellingBump ((χ ∘ gapIndex) p) A := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simpa only [Function.comp_apply,paperGapIndex_absolute_dot] using (hχ q hq).cancellingBump
    rw [show ⟪v,F w⟫ = paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
      (ψ ∘ gapIndex) (χ ∘ gapIndex) f from
        paperOrderedCLM_physical_coeff_dot P Q U s ψ χ A a b r hr hU hEq
          (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump) v w]
    calc
      _ ≤ D*separatedIntegratedCostDot r (8*A) (8*A) (48*A) (48*A) :=
        paperArrayCoefficient_bound_dot _ _ _ f _ r a b A D hr.le hrSep hA hD hψ' hχ' hzero hf hpt
      _ ≤ D*separatedIntegratedCostDot r₀ (8*A) (8*A) (48*A) (48*A) :=
        mul_le_mul_of_nonneg_left (paperIntegratedCost_mono_dot hr.le hrr hA) hD
      _ = _ := by dsimp [D,K]; ring
  have hSchur : BandSchurData F B K c := ⟨hB,hK,hc,hInput,hFar⟩
  exact (hSchur.norm_bound hd).trans (le_max_left _ _)

#print axioms paperIntegratedCost_mono_dot
#print axioms general_ordered_physical_mask_norm_dot
end Flandrin.Graph
