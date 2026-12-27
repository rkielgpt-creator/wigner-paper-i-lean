module
public import OpposingGlobalPartitionDot
public import OpposingGlobalPhysicalTubeDot
public import ShearVacuumAngular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! Final global assembly of Supplement Theorem 4.1, using the actual
physical Eq.4.3 of the author (not a surrogate operator) and the
author's exact uniform_angular_exterior. Bounded R is unconditional.
For R≥1 the only remaining explicitly quantified analytic inputs are
the three local small-square/residual-axis estimates from §5 and the
weighted four-dimensional Prop.6.1 estimate. The dimension-one
Trapasso input is kept separate: no fictitious j=3 is used. The final
paper declaration must discharge all these inputs, and this
intermediate assembly is not presented as a completed theorem. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Complex Filter Set
open Wigner.Opposing.Tube
open Flandrin.InverseCutoff
open scoped Topology ComplexInnerProductSpace

def offSmallPiece (ε : ℝ) {δ wide : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (p : ℝ × ℝ) : ℝ :=
  globalOffTubeMask ε hδ p*smallSquareMask ε hw p

def offXPiece (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  globalOffTubeMask ε hδ p*residualXMask ε hw hn p

def offYPiece (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  globalOffTubeMask ε hδ p*residualYMask ε hw hn p

def offExteriorPiece (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  globalOffTubeMask ε hδ p*exteriorResidualMask ε hw hn p

def physicalAngularMasked (d : ℕ) (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (m : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : PhysOp d :=
  ((m p:ℝ):ℂ) • angularUncutOperator ε R hσ p

theorem mask_product_bounds {a b : ℝ} (ha : 0 ≤ a ∧ a≤1) (hb : 0 ≤ b ∧ b≤1) :
    0 ≤ a*b ∧ a*b≤1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

theorem offSmallPiece_bounds (ε : ℝ) {δ wide : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (p : ℝ × ℝ) : 0 ≤ offSmallPiece ε hδ hw p ∧ offSmallPiece ε hδ hw p≤1 :=
  mask_product_bounds (offTubeMask_bounds ε hδ p) (smallSquareMask_bounds ε hw p)

theorem offXPiece_bounds (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) (p : ℝ × ℝ) : 0 ≤ offXPiece ε hδ hw hn p ∧ offXPiece ε hδ hw hn p≤1 :=
  mask_product_bounds (offTubeMask_bounds ε hδ p) (residualXMask_bounds ε hw hn p)

theorem offYPiece_bounds (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) (p : ℝ × ℝ) : 0 ≤ offYPiece ε hδ hw hn p ∧ offYPiece ε hδ hw hn p≤1 :=
  mask_product_bounds (offTubeMask_bounds ε hδ p) (residualYMask_bounds ε hw hn p)

theorem offExteriorPiece_bounds (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ)
    (hw : 0 < wide) (hn : 0 < narrow) (hwn : narrow≤wide/2) (p : ℝ × ℝ) :
    0 ≤ offExteriorPiece ε hδ hw hn p ∧ offExteriorPiece ε hδ hw hn p≤1 :=
  mask_product_bounds (offTubeMask_bounds ε hδ p) (exteriorResidualMask_bounds ε hw hn hwn p)

theorem offSmallPiece_continuous (ε : ℝ) {δ wide : ℝ} (hδ : 0 < δ) (hw : 0 < wide) :
    Continuous (offSmallPiece ε hδ hw) :=
  (globalOffTubeMask_continuous ε hδ).mul (smallSquareMask_continuous ε hw)

theorem offXPiece_continuous (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) : Continuous (offXPiece ε hδ hw hn) :=
  (globalOffTubeMask_continuous ε hδ).mul (residualXMask_continuous ε hw hn)

theorem offYPiece_continuous (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) : Continuous (offYPiece ε hδ hw hn) :=
  (globalOffTubeMask_continuous ε hδ).mul (residualYMask_continuous ε hw hn)

theorem offExteriorPiece_continuous (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) : Continuous (offExteriorPiece ε hδ hw hn) :=
  (globalOffTubeMask_continuous ε hδ).mul (exteriorResidualMask_continuous ε hw hn)

theorem physicalAngularMasked_integrable {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) {σ : ℝ} (hσ : 0 < σ) {m : ℝ × ℝ → ℝ} (hm : Continuous m)
    (hM : ∀ p, 0 ≤ m p ∧ m p≤1) :
    Integrable (physicalAngularMasked d ε R hσ m) (volume : Measure (ℝ × ℝ)) := by
  apply (angularUncutOperator_integrable (d:=d) hd hε R hσ).norm.mono'
  · exact ((Complex.continuous_ofReal.comp hm).smul
      (angularUncutOperator_continuous (d:=d) hε R hσ)).aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      unfold physicalAngularMasked
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hM p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hM p).2

theorem physical_mask_partition (d : ℕ) (ε R : ℝ) {σ δ wide narrow : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) :
    angularUncutOperator (d:=d) ε R hσ p =
      physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p+
      physicalAngularMasked d ε R hσ (offSmallPiece ε hδ hw) p+
      physicalAngularMasked d ε R hσ (offXPiece ε hδ hw hn) p+
      physicalAngularMasked d ε R hσ (offYPiece ε hδ hw hn) p+
      physicalAngularMasked d ε R hσ (offExteriorPiece ε hδ hw hn) p := by
  unfold physicalAngularMasked
  have hs (a b : ℝ) :
      ((a+b:ℝ):ℂ) • angularUncutOperator (d:=d) ε R hσ p =
      (a:ℂ) • angularUncutOperator (d:=d) ε R hσ p +
      (b:ℂ) • angularUncutOperator (d:=d) ε R hσ p := by
    rw [Complex.ofReal_add]
    exact add_smul (a:ℂ) (b:ℂ) (angularUncutOperator (d:=d) ε R hσ p)
  rw [← hs, ← hs, ← hs, ← hs]
  have h := global_partition ε hδ hw hn p
  unfold offSmallPiece offXPiece offYPiece offExteriorPiece
  rw [h,Complex.ofReal_one,one_smul]

/-- Exactly the actual Eq4.3 frequency integral split into five
absolutely integrable pieces. No rearrangement of a merely
conditionally convergent oscillatory integral is used. -/
theorem angular_integral_partition {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    {σ δ wide narrow : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) :
    (∫ p : ℝ × ℝ, angularUncutOperator (d:=d) ε R hσ p) =
      (∫ p, physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p)+
      (∫ p, physicalAngularMasked d ε R hσ (offSmallPiece ε hδ hw) p)+
      (∫ p, physicalAngularMasked d ε R hσ (offXPiece ε hδ hw hn) p)+
      (∫ p, physicalAngularMasked d ε R hσ (offYPiece ε hδ hw hn) p)+
      (∫ p, physicalAngularMasked d ε R hσ (offExteriorPiece ε hδ hw hn) p) := by
  have hT := physicalAngularMasked_integrable hd hε R hσ (globalTubeMask_continuous ε hδ)
    (tubeMask_bounds ε hδ)
  have hL := physicalAngularMasked_integrable hd hε R hσ (offSmallPiece_continuous ε hδ hw)
    (offSmallPiece_bounds ε hδ hw)
  have hX := physicalAngularMasked_integrable hd hε R hσ (offXPiece_continuous ε hδ hw hn)
    (offXPiece_bounds ε hδ hw hn)
  have hY := physicalAngularMasked_integrable hd hε R hσ (offYPiece_continuous ε hδ hw hn)
    (offYPiece_bounds ε hδ hw hn)
  have hE := physicalAngularMasked_integrable hd hε R hσ (offExteriorPiece_continuous ε hδ hw hn)
    (offExteriorPiece_bounds ε hδ hw hn hwn)
  simp_rw [physical_mask_partition d ε R hσ hδ hw hn]
  rw [integral_add (((hT.fun_add hL).fun_add hX).fun_add hY) hE,
      integral_add ((hT.fun_add hL).fun_add hX) hY,
      integral_add (hT.fun_add hL) hX,integral_add hT hL]

theorem exteriorPiece_author_support {ε δ wide narrow : ℝ} (hδ : 0 < δ) (hw : 0 < wide)
    (hn : 0 < narrow) (hwn : narrow≤wide/2) (p : ℝ × ℝ)
    (hp : ((offExteriorPiece ε hδ hw hn p:ℝ):ℂ) ≠ 0) :
    angularExterior ε (δ/2) (narrow/2) p := by
  have hp' : offExteriorPiece ε hδ hw hn p≠0 := fun h=>hp (by simp [h])
  obtain ⟨ht,hx,hy⟩ := exterior_with_offTube_support ε hδ hw hn hwn p hp'
  change narrow/2≤|angularAxisX ε p| ∧ narrow/2≤|angularAxisY ε p| ∧
    δ/2≤|tubeCoordinate ε p|
  exact ⟨hx,hy,ht⟩

/-- Invoke, rather than reprove, the author's checked exterior theorem
at the exact narrower radius and half-tube. -/
theorem exteriorPiece_uniform {d : ℕ} (hd : 1≤d) {ε δ wide narrow : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hw : 0 < wide) (hn : 0 < narrow) (hwn : narrow≤wide/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ R : ℝ} (hσ : 0 < σ), σ*R=1 →
      ‖∫ p : ℝ × ℝ, physicalAngularMasked d ε R hσ (offExteriorPiece ε hδ hw hn) p‖≤C := by
  obtain ⟨C,hC,h⟩ := uniform_angular_exterior (d:=d) hd hε
    (δ:=δ/2) (κ:=narrow/2) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro σ R hσ hR
  let m := fun p : ℝ × ℝ => ((offExteriorPiece ε hδ hw hn p:ℝ):ℂ)
  have hm : Measurable m :=
    (Complex.continuous_ofReal.comp (offExteriorPiece_continuous ε hδ hw hn)).measurable
  have hM (p : ℝ × ℝ) : ‖m p‖≤1 := by
    have hB := offExteriorPiece_bounds ε hδ hw hn hwn p
    unfold m
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB.1]
    exact hB.2
  exact (h hσ hR m hm hM (exteriorPiece_author_support hδ hw hn hwn)).2.2

/-- Exact fixed bounded-R estimate, independent of local or exterior
oscillatory analysis. This is simply monotonicity of the actual
finite-volume mask and the pointwise Wigner operator bound. -/
theorem paperCut_mono {d : ℕ} (ε : ℝ) {R S : ℝ} (hRS : R≤S) :
    paperCut (d:=d) ε R ⊆ paperCut (d:=d) ε S := by
  intro z hz
  change paperQPlus ε z≤R ∧ paperQMinus ε z≤R at hz
  change paperQPlus ε z≤S ∧ paperQMinus ε z≤S
  exact ⟨hz.1.trans hRS,hz.2.trans hRS⟩

theorem paperIndicator_norm_mono {d : ℕ} (ε : ℝ) {R S : ℝ} (hRS : R≤S) (z : PhaseX d) :
    ‖paperIndicator ε R z‖≤‖paperIndicator ε S z‖ := by
  by_cases hR : z∈paperCut ε R
  · have hS := paperCut_mono (d:=d) ε hRS hR
    simp [paperIndicator,hR,hS]
  · by_cases hS : z∈paperCut ε S <;> simp [paperIndicator,hR,hS]

theorem paperCut_boundedR {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) (hR1 : R≤1) :
    ‖paperCutOperator (d:=d) ε hR‖≤symbolCost (paperIndicator (d:=d) ε 1) := by
  unfold paperCutOperator
  refine (weightedWeyl_bound (paperIndicator ε R) (paperIndicator_integrable ε hR)).trans ?_
  unfold symbolCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact integral_mono (paperIndicator_integrable (d:=d) ε hR).norm
    (paperIndicator_integrable (d:=d) ε (by norm_num : 0<(1:ℝ))).norm
      (paperIndicator_norm_mono ε hR1)

theorem tube_normalization (d : ℕ) (ε R : ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (p : ℝ × ℝ) :
    physicalTubeFamily d ε R hσ (centeredBump δ hδ) p =
      (ε/Real.pi:ℝ) • physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p := by
  unfold physicalTubeFamily physicalAngularMasked globalTubeMask
  change ((centeredBump δ hδ (tubeCoordinate ε p):ℝ):ℂ) •
      (((ε/Real.pi:ℝ):ℂ) • angularUncutOperator ε R hσ p) =
    ((ε/Real.pi:ℝ):ℂ) • (((centeredBump δ hδ (tubeCoordinate ε p):ℝ):ℂ) •
      angularUncutOperator ε R hσ p)
  rw [smul_smul,smul_smul,mul_comm]

theorem tube_integral_unscaled_bound {d n : ℕ} (h4 : d+n=4) (hn : n≤2)
    {ε σ R δ CT : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ≤1)
    (hδ : 0 < δ) (hδwidth : δ≤1/(16*shearB ε))
    (hTube : ‖∫ p : ℝ × ℝ,
      tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R n (centeredBump δ hδ) p‖≤CT) :
    ‖∫ p : ℝ × ℝ, physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p‖≤
      (Real.pi/ε)*CT := by
  have hb := physicalTube_integral_bound h4 hn (centeredBump δ hδ) hε hσ hσ1 hδwidth
    (centeredBump_continuous hδ) (fun u=>⟨centeredBump_nonneg hδ u,centeredBump_le_one hδ u⟩)
    (fun u hu=>centeredBump_zero hδ u hu.le) hTube
  simp_rw [tube_normalization d ε R hσ hδ] at hb
  rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hε Real.pi_pos)] at hb
  have h' : ‖∫ p : ℝ × ℝ, physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p‖ ≤
      CT/(ε/Real.pi) :=
    (le_div_iff₀ (div_pos hε Real.pi_pos)).2 (by simpa only [mul_comm] using hb)
  refine h'.trans_eq ?_
  field_simp [hε.ne',Real.pi_ne_zero]

/-- Uniform local analytic bound on the actual small-square or residual
axis integrals. This is an explicit *future theorem input*, not an
axiom. The constants are independent of R≥1. -/
def LocalMaskedBound (d : ℕ) (ε : ℝ) (m : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1≤R,
    ‖∫ p : ℝ × ℝ, physicalAngularMasked d ε R
      (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)) m p‖≤C

/-- Exact normalized 4D Prop6.1 bound. This is the remaining uniform
caustic analytic input, not implied by fixed-σ absolute integrability. -/
def WeightedTubeBound (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : Prop :=
  ∃ CT : ℝ, 0 ≤ CT ∧ ∀ R : ℝ, ∀ hR : 1≤R,
    ‖∫ p : ℝ × ℝ, tubeWeightedAction
      (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
        ε R⁻¹ R n (centeredBump δ hδ) p‖≤CT

/-- Global Theorem 4.1 in dimensions 2,3,4, from the separately
proved local analytic bounds. All physical normalization, bounded-R,
fixed-σ integrability, exterior estimate, multiplicative partition,
and compression have been reduced to explicit actual lemmas here.
The final unconditional theorem must supply hL,hX,hY,hT. -/
theorem opposing_uniform_from_local_and_tube {d n : ℕ} (hd : 0 < d)
    (h4 : d+n=4) (hn₂ : n≤2) {ε δ wide narrow : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδwidth : δ≤1/(16*shearB ε))
    (hw : 0 < wide) (hn : 0 < narrow) (hwn : narrow≤wide/2)
    (hL : LocalMaskedBound d ε (offSmallPiece ε hδ hw))
    (hX : LocalMaskedBound d ε (offXPiece ε hδ hw hn))
    (hY : LocalMaskedBound d ε (offYPiece ε hδ hw hn))
    (hT : WeightedTubeBound ε hδ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0<R,
      ‖paperCutOperator (d:=d) ε hR‖≤C := by
  obtain ⟨CL,hCL,hL⟩ := hL
  obtain ⟨CX,hCX,hX⟩ := hX
  obtain ⟨CY,hCY,hY⟩ := hY
  obtain ⟨CT,hCT,hT⟩ := hT
  obtain ⟨CE,hCE,hE⟩ := exteriorPiece_uniform (d:=d) hd hε hδ hw hn hwn
  let C0 := symbolCost (paperIndicator (d:=d) ε 1)
  let C1 := (ε/(2*Real.pi^2))*((Real.pi/ε)*CT+CL+CX+CY+CE)
  have hC0 : 0 ≤ C0 := symbolCost_nonneg _
  have hC1 : 0 ≤ C1 := by unfold C1; positivity
  refine ⟨C0+C1,add_nonneg hC0 hC1,?_⟩
  intro R hR
  by_cases hR1 : R≤1
  · exact (paperCut_boundedR ε hR hR1).trans (le_add_of_nonneg_right hC1)
  · have hRlarge : 1≤R := le_of_lt (lt_of_not_ge hR1)
    let σ := R⁻¹
    have hσ : 0 < σ := inv_pos.mpr hR
    have hσ1 : σ≤1 := by
      dsimp [σ]
      exact inv_le_one_of_one_le₀ hRlarge
    have hσR : σ*R=1 := inv_mul_cancel₀ hR.ne'
    have hTube4 := hT R hRlarge
    have hTb := tube_integral_unscaled_bound h4 hn₂ hε hσ hσ1 hδ hδwidth hTube4
    have hLb := hL R hRlarge
    have hXb := hX R hRlarge
    have hYb := hY R hRlarge
    have hEb := hE hσ hσR
    rw [(physical_inverse_cutoff_eq_4_3 hd hε hσ hR).2,
      angular_integral_partition hd hε R hσ hδ hw hn hwn,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/(2*Real.pi^2))]
    have hSum :
        ‖(∫ p, physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p)+
          (∫ p, physicalAngularMasked d ε R hσ (offSmallPiece ε hδ hw) p)+
          (∫ p, physicalAngularMasked d ε R hσ (offXPiece ε hδ hw hn) p)+
          (∫ p, physicalAngularMasked d ε R hσ (offYPiece ε hδ hw hn) p)+
          (∫ p, physicalAngularMasked d ε R hσ (offExteriorPiece ε hδ hw hn) p)‖ ≤
          (Real.pi/ε)*CT+CL+CX+CY+CE := by
      calc
        _ ≤ ‖(∫ p, physicalAngularMasked d ε R hσ (globalTubeMask ε hδ) p)+
            (∫ p, physicalAngularMasked d ε R hσ (offSmallPiece ε hδ hw) p)+
            (∫ p, physicalAngularMasked d ε R hσ (offXPiece ε hδ hw hn) p)+
            (∫ p, physicalAngularMasked d ε R hσ (offYPiece ε hδ hw hn) p)‖+
            ‖∫ p, physicalAngularMasked d ε R hσ (offExteriorPiece ε hδ hw hn) p‖ :=
          norm_add_le _ _
        _ ≤ _ := by
          refine add_le_add ?_ hEb
          refine (norm_add_le _ _).trans (add_le_add ?_ hYb)
          refine (norm_add_le _ _).trans (add_le_add ?_ hXb)
          exact (norm_add_le _ _).trans (add_le_add hTb hLb)
    exact (mul_le_mul_of_nonneg_left hSum (by positivity)).trans (le_add_of_nonneg_left hC0)

/-- The paper's d=1 case uses the already cited independent planar
Trapasso bound. Do not extend Prop.6.1 to j=3. A verified exact planar
norm theorem, still pending in the shared proof effort, must supply
the one-dimensional input. -/
def OneDimensionalOpposingUniform (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, ∀ hR : 0<R, ‖paperCutOperator (d:=1) ε hR‖≤C

theorem all_small_dimensions_from_one_and_high (ε : ℝ)
    (hOne : OneDimensionalOpposingUniform ε)
    (hHigh : ∀ d : ℕ, 2≤d → d≤4 → ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, ∀ hR : 0<R,
      ‖paperCutOperator (d:=d) ε hR‖≤C) :
    ∀ d : ℕ, 1≤d → d≤4 → ∃ C : ℝ, 0≤C ∧ ∀ R : ℝ, ∀ hR : 0<R,
      ‖paperCutOperator (d:=d) ε hR‖≤C := by
  intro d hd h4
  by_cases h : d=1
  · subst d
    exact hOne
  · exact hHigh d (by omega) h4

#print axioms angular_integral_partition
#print axioms exteriorPiece_uniform
#print axioms paperCut_boundedR
#print axioms opposing_uniform_from_local_and_tube
#print axioms all_small_dimensions_from_one_and_high
end Flandrin.OpposingGlobal
