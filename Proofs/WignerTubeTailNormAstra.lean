module
public import OpposingGlobalPhysicalTubeDot
public import WignerOpposingTubeCoordinatesDot

@[expose] public section
/-! The uniform pointwise estimate for the actual operator-valued tube.
Both variables run over all of ℝ. The estimate uses the exact Weyl norm
including the damping shift. -/
noncomputable section
namespace Flandrin.OpposingGlobal.Tail
open MeasureTheory Real Wigner.Opposing.Tube Flandrin.InverseCutoff
open Flandrin.Shear hiding center

theorem center_lower {b : ℝ} (hb : 1 ≤ b) (τ : ℝ) :
    1 + |τ| ≤ center b τ := by
  have hc := (center_bounds hb (abs_nonneg τ)).1
  rw [center_abs_eq] at hc
  have ht : 2*|τ| ≤ center b τ := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    rw [center_sq (zero_le_one.trans hb), mul_pow, sq_abs]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg τ)]
  linarith

theorem coordinate_small {ε δ : ℝ} (hδ : δ ≤ 1/(16*shearB ε)) {p : ℝ × ℝ}
    (hp : absoluteTubeCond ε δ p) : |tubeCoordinate ε p| ≤ 1 := by
  have hb := shearB_one_le ε
  exact hp.trans (hδ.trans ((div_le_iff₀ (by positivity)).2 (by linarith)))

/-- The original γ coordinate, without restricting the signs of τ,t.
The inequality also holds at τ=0 with Lean's totalized division. -/
theorem gamma_comparison {ε δ : ℝ} (hδ : δ ≤ 1/(16*shearB ε)) {p : ℝ × ℝ}
    (hp : absoluteTubeCond ε δ p) :
    |p.1| * |gamma (shearB ε) p.1 p.2| ≤ (1+|p.1|)*|tubeCoordinate ε p| := by
  by_cases hτ : p.1 = 0
  · rw [hτ,abs_zero,zero_mul]
    positivity
  let b := shearB ε
  have hb : 1 ≤ b := shearB_one_le ε
  have hb' := zero_lt_one.trans_le hb
  have h : (|p.2|-center b p.1)*(|p.2|+center b p.1) = 8*b*p.1*gamma b p.1 p.2 := by
    nlinarith only [center_sq (τ:=p.1) hb'.le, gamma_identity (t:=p.2) hb'.ne' hτ, sq_abs p.2]
  have hc := center_bounds hb (abs_nonneg p.1)
  rw [center_abs_eq] at hc
  have ht : |p.2| - center b p.1 ≤ 1 := (abs_le.mp (coordinate_small hδ hp)).2
  have hu : |p.2|+center b p.1 ≤ 8*b*(1+|p.1|) := by
    nlinarith only [hc.2, ht, hb, mul_nonneg hb'.le (abs_nonneg p.1)]
  have h' := congrArg abs h
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8), abs_of_pos hb',
    abs_of_nonneg (show 0 ≤ |p.2|+center b p.1 by linarith [abs_nonneg p.2,hc.1])] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < 8*b by positivity)).mp
  change 8*b*(|p.1| *|gamma b p.1 p.2|) ≤ 8*b*((1+|p.1|)*abs (|p.2|-center b p.1))
  nlinarith only [h', mul_le_mul_of_nonneg_left hu (abs_nonneg (|p.2|-center b p.1))]

def denominator4 (b σ τ t : ℝ) : ℝ := D b (dampFreq σ τ) t + 2*√b*σ

theorem denominator4_pos {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    0 < denominator4 b σ τ t := by
  exact add_pos_of_pos_of_nonneg (D_pos hb (show 0 < (dampFreq σ τ).re by simpa) t) (by positivity)

theorem denominator4_lower {b σ τ t : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (ht : abs (|t|-center b τ) ≤ 1) :
    (1+|τ|) * (σ + abs (|t|-center b τ)) ≤ (5+4*b)*denominator4 b σ τ t := by
  let S := denominator4 b σ τ t
  let d := D b (dampFreq σ τ) t
  have hb0 := zero_lt_one.trans_le hb
  have hd : 0 < d := D_pos hb0 (by simpa using hσ) _
  have hdS : d ≤ S := le_add_of_nonneg_right (by positivity)
  have htτ : |τ| ≤ |t| := by linarith [(abs_le.mp ht).1, center_lower hb τ]
  have ha : (1+|τ|)*σ ≤ S := by
    have hd' : √b*σ*|t| ≤ d := D_t hb0 hσ τ t
    have hs := one_le_sqrt.mpr hb
    have hσ' := mul_le_mul_of_nonneg_right hs hσ.le
    change _ ≤ d+2*√b*σ
    nlinarith only [hσ', hd', hσ, mul_le_mul_of_nonneg_left htτ hσ.le,
      mul_le_mul_of_nonneg_right hσ' (abs_nonneg t)]
  have hσS : σ^2 ≤ S := by
    nlinarith only [hσ1, ha, mul_le_mul_of_nonneg_right hσ1 hσ.le, mul_nonneg hσ.le (abs_nonneg τ)]
  have hbnd : |1-t^2/4+b*Complex.normSq (dampFreq σ τ)| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg _) hd.le).mp
    unfold d
    rw [D_sq hb0, sq_abs]
    exact le_add_of_nonneg_right (by positivity)
  rw [Complex.normSq_apply, dampFreq_re, dampFreq_im] at hbnd
  have hbnd' : |(|t|-center b τ)*(|t|+center b τ)| ≤ 4*(1+b)*S := by
    rw [abs_le]
    constructor <;> nlinarith only [hdS, (abs_le.mp hbnd).1, (abs_le.mp hbnd).2,
      mul_le_mul_of_nonneg_left hσS hb0.le, mul_nonneg hb0.le (sq_nonneg σ),
      center_sq (τ:=τ) hb0.le, sq_abs t]
  have hu : 1+|τ| ≤ |t|+center b τ := by linarith [center_lower hb τ, abs_nonneg t]
  have hsum : 0 ≤ |t|+center b τ := by linarith [abs_nonneg τ]
  rw [abs_mul, abs_of_nonneg hsum] at hbnd'
  change _ ≤ (5+4*b)*S
  nlinarith only [ha, hbnd', mul_le_mul_of_nonneg_right hu (abs_nonneg (|t|-center b τ))]

theorem fourFamily_pointwise {ε σ δ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hδ : δ ≤ 1/(16*shearB ε)) {p : ℝ × ℝ} (hp : absoluteTubeCond ε δ p) :
    ‖globalShearFamily 4 ε hσ p‖ * ((1+|p.1|)*(σ+|tubeCoordinate ε p|))^2
      ≤ (5+4*shearB ε)^2 := by
  have hd := denominator4_pos (paperB_pos ε) hσ p.1 p.2
  have hb := denominator4_lower (b:=shearB ε) (τ:=p.1) (t:=p.2) (shearB_one_le ε)
    hσ hσ1 (coordinate_small hδ hp)
  unfold globalShearFamily
  rw [dampedShear_exact,ShearVacuum.weyl_norm,Shear.dampFreq_re]
  change denominator4 (paperB ε) σ p.1 p.2 ^ (-(4:ℝ)/2) * _ ≤ _
  rw [show -(4:ℝ)/2= -2 by norm_num, Real.rpow_neg hd.le, Real.rpow_two,
    inv_mul_eq_div, div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

def budget (ε M : ℝ) : ℝ := M * fixedTubeWeightConstant ε 1 1 * (5+4*shearB ε)^2

theorem budget_nonneg (ε : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ budget ε M :=
  mul_nonneg (mul_nonneg hM (fixedTubeWeightConstant_nonneg ε 1 1)) (sq_nonneg _)

theorem tube_pointwise {ε σ R δ M : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσR : σ*R = 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hj : j ≤ 2) (hχ : ∀ u, |χ u| ≤ M)
    {p : ℝ × ℝ} (hp : absoluteTubeCond ε δ p) :
    ‖tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ p‖ *
      (1+|p.1|)^3 * (σ+|tubeCoordinate ε p|)^2 ≤ budget ε M := by
  have hM := (abs_nonneg (χ 0)).trans (hχ 0)
  have hw := weightedTube_linear_decay (R:=R) hσ hσ1 hδ hj p hp
  have hw' : fixedTubeWeightConstant ε σ R = fixedTubeWeightConstant ε 1 1 := by
    unfold fixedTubeWeightConstant; rw [hσR,one_mul]
  rw [hw', ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hw
  have ha := fourFamily_pointwise hσ hσ1 hδ hp
  unfold tubeWeightedAction budget
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = |χ (tubeCoordinate ε p)| * (‖tubeWeight ε σ p.1 p.2 R j‖ * (1+|p.1|)) *
        (‖globalShearFamily 4 ε hσ p‖ * ((1+|p.1|)*(σ+|tubeCoordinate ε p|))^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (hχ _) hw (by positivity) hM) ha (by positivity)
      (mul_nonneg hM (fixedTubeWeightConstant_nonneg ε 1 1))

end Flandrin.OpposingGlobal.Tail
