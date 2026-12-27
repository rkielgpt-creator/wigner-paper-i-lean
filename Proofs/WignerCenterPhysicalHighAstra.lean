module
public import WignerCenterHighCoreAstra

@[expose] public section
/-! Exact high central weak matrix coefficient, including all
normalizations of the convolution and the translated Gaussian packets. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingCutoff.Small OpposingGlobal
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

abbrev HighAux := Four × Four

def hpD (b σ h τ : ℝ) := highD b σ (params b σ τ h 1)
def hpU (b σ h τ : ℝ) := highU b σ (params b σ τ h 1)
def hpV (b σ h τ : ℝ) := highV b σ (params b σ τ h 1)
def hpA (b σ h τ : ℝ) := outPhase b σ τ h 1
def hpB (b σ h τ : ℝ) := inPhase b σ τ h 1
def hpOut (b σ h τ : ℝ) (w : HighAux) := highOutLinear (hpA b σ h τ) (hpU b σ h τ) w.1 w.2
def hpIn (b σ h τ : ℝ) (w : HighAux) := highInLinear (hpB b σ h τ) (hpV b σ h τ) w.1 w.2
def hpWeight (b σ h τ : ℝ) (w : HighAux) :=
  highWeight (hpA b σ h τ) (hpB b σ h τ) (hpU b σ h τ) (hpV b σ h τ) w.1 w.2
def hpOutput (b σ h τ : ℝ) (w : HighAux) :=
  vec (σ/4) (hpA b σ h τ + 2*hpD b σ h τ) (hpOut b σ h τ w)
def hpInput (b σ h τ : ℝ) (w : HighAux) :=
  vec (σ/4) (hpB b σ h τ - 2*hpD b σ h τ) (hpIn b σ h τ w)

theorem quarter_pos {σ : ℝ} (hσ : 0 < σ) : 0 < σ/4 := by positivity

def highPair (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (f g : H4) (τ : ℝ) (w : HighAux) :=
  hpWeight b σ h τ w * (inner ℂ (hpInput b σ h τ w) (localData (quarter_pos hσ) f (-w.1)) *
    inner ℂ (localData (quarter_pos hσ) g w.1) (hpOutput b σ h τ w))

def highScore (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (f g : H4) (τ : ℝ) (w : HighAux) :=
  major 1 0 w.2 *
    (‖inner ℂ (hpInput b σ h τ w) (localData (quarter_pos hσ) f (-w.1))‖^2 +
     ‖inner ℂ (hpOutput b σ h τ w) (localData (quarter_pos hσ) g w.1)‖^2)

def highFactor (b σ h τ : ℝ) :=
  pref b σ τ * convFactor (σ/4) (hpD b σ h τ) * (((σ/4)*(σ/4):ℝ):ℂ)⁻¹

theorem highPair_bound (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (f g : H4) (τ : ℝ) (w : HighAux) :
    ‖highPair b hσ h f g τ w‖ ≤ highScore b hσ h f g τ w := by
  unfold highPair highScore
  rw [norm_mul,norm_mul,norm_inner_symm (localData (quarter_pos hσ) g w.1)]
  refine mul_le_mul (highWeight_bound _ _ _ _ _ _) ?_ (by positivity) (major_nonneg _ _ _)
  nlinarith [sq_nonneg
    (‖inner ℂ (hpInput b σ h τ w) (localData (quarter_pos hσ) f (-w.1))‖ -
     ‖inner ℂ (hpOutput b σ h τ w) (localData (quarter_pos hσ) g w.1)‖)]

theorem highScore_nonneg (b : ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (f g : H4)
    (τ : ℝ) (w : HighAux) : 0 ≤ highScore b hσ h f g τ w :=
  mul_nonneg (major_nonneg _ _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem physical_high_resolve {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (ε h : ℝ) (f g : PhysicalH 4) :
    let b := shearB ε
    inner ℂ g (globalShearFamily 4 ε hσ (τ,time b σ τ h) f) =
    highFactor b σ h τ * ∫ z, ∫ ξ, highPair b hσ h (cartesianView 4 f) (cartesianView 4 g) τ (z,ξ) := by
  intro b
  have hb : 0 < b := zero_lt_one.trans_le (shearB_one_le ε)
  let p := params b σ τ h 1
  let a := outPhase b σ τ h 1
  let c := inPhase b σ τ h 1
  let u := highU b σ p
  let v := highV b σ p
  rw [form_physical,high_core hb hσ hτ,frame_exchange (quarter_pos hσ) _
    (highRest_cont a c u v) (highRest_norm a c u v)]
  simp_rw [local_high_formula (quarter_pos hσ)]
  rw [integral_const_mul,← mul_assoc,← mul_assoc]
  rfl

theorem hpD_bound {b σ h τ H : ℝ} (hσ : 0 < σ)
    (he : |errC b (params b σ τ h 1)| ≤ H) :
    |hpD b σ h τ| ≤ 2*(σ/4)*H := by
  rw [hpD,highD,abs_mul,abs_div,abs_of_pos hσ,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_left he hσ.le]

theorem normalized_high_bound {b σ q τ h H : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ)
    (hq : 1 ≤ q) (hτ : q ≤ τ) (he : |errC b (params b σ τ h 1)| ≤ H) :
    ‖highFactor b σ h τ‖ ≤ 16*(1+(2*H)^2)/(π^2*q^2) := by
  have hq₀ := zero_lt_one.trans_le hq
  have ht := hq₀.trans_le hτ
  rw [highFactor,norm_mul,norm_mul,norm_inv,Complex.norm_of_nonneg (by positivity : 0 ≤ σ/4*(σ/4))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul ((pref_bound hb ht σ).trans
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ hq₀.le hτ 2)))
    (highFactor_bound (quarter_pos hσ) (hpD_bound hσ he)) (norm_nonneg _) (by positivity))
    (by positivity : 0 ≤ (σ/4*(σ/4))⁻¹)).trans_eq ?_
  field_simp
  ring

end Flandrin.OpposingCenter.Pure
