module
public import WignerOpposingTubeScalarDot
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

/-! Global supplement Theorem 4.1 assembly: fixed-positive-damping
absolute Bochner integrability of the weighted four-dimensional tube
integral. Reuse the already checked exact tube scalar estimates in
WignerOpposingTubeScalarDot. This is not Proposition 6.1's uniform
oscillatory estimate. The new seam permits applying actual vacuum
compression, a bounded linear map on operators, to the whole integral.
All dimension-dependent uniform local analytic estimates remain
separate. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Complex Filter Set
open Wigner.Opposing.Tube
open scoped Topology

def tubeCoordinate (ε : ℝ) (p : ℝ × ℝ) : ℝ := |p.2|-center (shearB ε) p.1

def absoluteTubeCond (ε δ : ℝ) (p : ℝ × ℝ) : Prop := |tubeCoordinate ε p| ≤ δ

theorem shearB_one_le (ε : ℝ) : 1 ≤ shearB ε := by
  unfold shearB
  linarith [sq_nonneg ε]

theorem center_abs_eq (b τ : ℝ) : center b |τ| = center b τ := by
  unfold Wigner.Opposing.Tube.center
  rw [sq_abs]

theorem denominator_im_actual (ε σ τ t : ℝ) :
    (denominator ε (frequency σ τ) t).im = 2*ε^2*σ*τ := by
  simp [denominator,frequency,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

/-- Both actual complex norms are invariant under the two frequency
reflections. Use the verified first-quadrant tube estimates without
losing any quadrant or sign of the actual weight. -/
theorem delta_norm_abs (b σ τ t : ℝ) :
    ‖delta b (frequency σ τ) t‖ =
      ‖delta b (frequency σ |τ|) |t|‖ := by
  have hr : (delta b (frequency σ τ) t).re = (delta b (frequency σ |τ|) |t|).re := by
    rw [delta_re,delta_re,sq_abs,sq_abs]
  have hi : (delta b (frequency σ τ) t).im^2 = (delta b (frequency σ |τ|) |t|).im^2 := by
    rw [delta_im,delta_im,mul_pow,mul_pow,sq_abs]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr]
  nlinarith only [hi]

theorem denominator_norm_abs (ε σ τ t : ℝ) :
    ‖denominator ε (frequency σ τ) t‖ =
      ‖denominator ε (frequency σ |τ|) |t|‖ := by
  have hr : (denominator ε (frequency σ τ) t).re = (denominator ε (frequency σ |τ|) |t|).re := by
    rw [denominator_re,denominator_re,sq_abs,sq_abs]
  have hi : (denominator ε (frequency σ τ) t).im^2 =
      (denominator ε (frequency σ |τ|) |t|).im^2 := by
    simp only [denominator_im_actual,mul_pow,sq_abs]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr]
  nlinarith only [hi]

theorem tubeWeight_exact_norm (ε σ τ t R : ℝ) (j : ℕ) :
    ‖tubeWeight ε σ τ t R j‖ =
      |ε| * Real.exp (σ*R)*(Real.sqrt ‖delta (shearB ε) (frequency σ τ) t‖)^j /
        (Real.pi*‖denominator ε (frequency σ τ) t‖) := by
  unfold tubeWeight
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_exp,Complex.mul_re,frequency,Complex.add_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,add_zero,abs_of_pos Real.pi_pos,half_power_norm]

theorem tubeWeight_norm_abs (ε σ τ t R : ℝ) (j : ℕ) :
    ‖tubeWeight ε σ τ t R j‖ = ‖tubeWeight ε σ |τ| |t| R j‖ := by
  rw [tubeWeight_exact_norm,tubeWeight_exact_norm,delta_norm_abs,denominator_norm_abs]

def fixedTubeWeightConstant (ε σ R : ℝ) : ℝ :=
  |ε| * Real.exp (σ*R)*16*shearB ε/Real.pi

theorem fixedTubeWeightConstant_nonneg (ε σ R : ℝ) :
    0 ≤ fixedTubeWeightConstant ε σ R := by
  have hb := shearB_one_le ε
  unfold fixedTubeWeightConstant
  positivity

/-- Verified tube weight estimate in all quadrants, reduced to exponent
one using exactly j∈{0,1,2}. σ∈(0,1] because the bounded-R regime does
not use inversion. -/
theorem weightedTube_linear_decay {ε σ R δ : ℝ} {j : ℕ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (p : ℝ × ℝ) (hp : absoluteTubeCond ε δ p) :
    ‖tubeWeight ε σ p.1 p.2 R j‖ ≤
      fixedTubeWeightConstant ε σ R*(1+|p.1|)⁻¹ := by
  let b := shearB ε
  let U := 1+|p.1|
  have hb : 1 ≤ b := shearB_one_le ε
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg p.1]
  have ht : abs (|p.2| - center b |p.1|) ≤ 1/(16*b) := by
    rw [center_abs_eq]
    exact hp.trans hδ
  have h := tube_weight_bound (R:=R) (j:=j) hσ.le hσ1 (abs_nonneg p.1) ht
  rw [← tubeWeight_norm_abs] at h
  have hBU : 1 ≤ b*U := one_le_mul_of_one_le_of_one_le hb hU1
  have hbase : 1 ≤ Real.sqrt (16*b*U) := by
    apply (Real.le_sqrt zero_le_one (by positivity)).2
    nlinarith only [hBU]
  have hpw := pow_le_pow_right₀ hbase hj
  rw [Real.sq_sqrt (by positivity : 0 ≤ 16*b*U)] at hpw
  calc
    _ ≤ |ε| * Real.exp (σ*R)*(Real.sqrt (16*b*U))^j/(Real.pi*U^2) := h
    _ ≤ |ε| * Real.exp (σ*R)*(16*b*U)/(Real.pi*U^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (by positivity)) (by positivity)
    _ = _ := by
      unfold fixedTubeWeightConstant b U
      field_simp [Real.pi_ne_zero,show 1+|p.1|≠0 by positivity] <;> ring

theorem tube_t_growth {ε δ : ℝ} (hδ : δ ≤ 1/(16*shearB ε))
    (p : ℝ × ℝ) (hp : absoluteTubeCond ε δ p) :
    1+|p.2| ≤ (2*shearB ε+2)*(1+|p.1|) := by
  let b := shearB ε
  let U := 1+|p.1|
  have hb : 1 ≤ b := shearB_one_le ε
  have hs := (center_bounds hb (abs_nonneg p.1)).2
  rw [center_abs_eq] at hs
  have ht : |p.2| ≤ center b p.1+δ := by
    have hu := (abs_le.mp hp).2
    change |p.2|-center b p.1 ≤ δ at hu
    linarith
  have hδ1 : δ ≤ 1 := hδ.trans ((div_le_iff₀ (by positivity : 0 < 16*b)).2 (by linarith))
  have hU : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg p.1]
  nlinarith [hs,ht,hδ1,hU]

/-- Exact elementary separable integrable majorant on a tube whose
second coordinate is O(1+|τ|). No oscillation is used here. -/
theorem inverse_cube_product_bound {U V C : ℝ} (hU : 0 < U) (hV : 0 < V) (hC : 0 < C)
    (h : V ≤ C*U) :
    U^(-3:ℝ) ≤ (C^(-3/2:ℝ))⁻¹*(U^(-3/2:ℝ)*V^(-3/2:ℝ)) := by
  have hP := Real.rpow_le_rpow_of_nonpos hV h (by norm_num : (-3/2:ℝ) ≤ 0)
  rw [Real.mul_rpow hC.le hU.le] at hP
  have hCpow : 0 < C^(-3/2:ℝ) := Real.rpow_pos_of_pos hC _
  calc
    _ = (C^(-3/2:ℝ))⁻¹*(U^(-3/2:ℝ)*(C^(-3/2:ℝ)*U^(-3/2:ℝ))) := by
      rw [show U^(-3:ℝ)=U^(-3/2:ℝ)*U^(-3/2:ℝ) by rw [← Real.rpow_add hU]; norm_num]
      field_simp [hCpow.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hU.le _)) (inv_nonneg.mpr hCpow.le)

def tubeProductMajor (p : ℝ × ℝ) : ℝ :=
  (1+|p.1|)^(-3/2:ℝ)*(1+|p.2|)^(-3/2:ℝ)

theorem tubeProductMajor_integrable : Integrable tubeProductMajor (volume : Measure (ℝ × ℝ)) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < (3/2:ℝ) := by norm_num
  have hi : Integrable (fun x : ℝ => (1+|x|)^(-3/2:ℝ)) := by
    simpa only [Real.norm_eq_abs, neg_div] using (integrable_one_add_norm (μ:=volume) h)
  exact hi.mul_prod hi

def tubeWeightedAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℝ × ℝ → E) (ε σ R : ℝ) (j : ℕ) (χ : ℝ → ℝ) (p : ℝ × ℝ) : E :=
  ((χ (tubeCoordinate ε p):ℝ):ℂ) • (tubeWeight ε σ p.1 p.2 R j • A p)

def tubeActionMajorConstant (ε σ R CA : ℝ) : ℝ :=
  fixedTubeWeightConstant ε σ R*CA*((2*shearB ε+2)^(-3/2:ℝ))⁻¹

/-- Pointwise absolute integrability guard for the actual weighted
frequency action. The input bound is the fixed-σ decay of A^(4),
obtained from the author's exact norm, not uniform caustic decay. -/
theorem weightedTubeAction_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℝ × ℝ → E) {ε σ R δ CA : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hCA : 0 ≤ CA)
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχsupp : ∀ u, δ < |u| → χ u=0)
    (hA : ∀ p, absoluteTubeCond ε δ p → ‖A p‖ ≤ CA*(1+|p.1|)^(-2:ℝ))
    (p : ℝ × ℝ) :
    ‖tubeWeightedAction A ε σ R j χ p‖ ≤ tubeActionMajorConstant ε σ R CA*tubeProductMajor p := by
  let U := 1+|p.1|
  let V := 1+|p.2|
  let C := 2*shearB ε+2
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; linarith [shearB_one_le ε]
  have hCpow : 0 < C^(-3/2:ℝ) := Real.rpow_pos_of_pos hC _
  have hW := fixedTubeWeightConstant_nonneg ε σ R
  by_cases hp : absoluteTubeCond ε δ p
  · have hw := weightedTube_linear_decay (R:=R) hσ hσ1 hδ hj p hp
    have hAP := hA p hp
    have hχp := hχ (tubeCoordinate ε p)
    unfold tubeWeightedAction
    rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hχp.1]
    calc
      _ ≤ ‖tubeWeight ε σ p.1 p.2 R j‖*‖A p‖ :=
        mul_le_of_le_one_left (by positivity) hχp.2
      _ ≤ (fixedTubeWeightConstant ε σ R*U⁻¹)*(CA*U^(-2:ℝ)) :=
        mul_le_mul hw hAP (norm_nonneg _) (by positivity)
      _ = fixedTubeWeightConstant ε σ R*CA*U^(-3:ℝ) := by
        rw [← Real.rpow_neg_one U]
        calc
          _ = fixedTubeWeightConstant ε σ R*CA*(U^(-1:ℝ)*U^(-2:ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hU]; norm_num
      _ ≤ _ := by
        unfold tubeActionMajorConstant tubeProductMajor
        have hTV : V ≤ C*U := tube_t_growth hδ p hp
        have hsplit := inverse_cube_product_bound hU hV hC hTV
        calc
          _ ≤ (fixedTubeWeightConstant ε σ R*CA)*((C^(-3/2:ℝ))⁻¹*(U^(-3/2:ℝ)*V^(-3/2:ℝ))) :=
            mul_le_mul_of_nonneg_left hsplit (mul_nonneg hW hCA)
          _ = _ := by unfold U V C; ring
  · have hp' : δ < |tubeCoordinate ε p| := lt_of_not_ge hp
    unfold tubeWeightedAction
    rw [hχsupp _ hp',Complex.ofReal_zero,zero_smul,norm_zero]
    unfold tubeActionMajorConstant tubeProductMajor
    exact mul_nonneg (mul_nonneg (mul_nonneg hW hCA) (inv_nonneg.mpr hCpow.le))
      (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg hV.le _))

/-- The needed absolute Bochner integrability; measurable actual
physical action is supplied by the author's Weyl construction. -/
theorem weightedTubeAction_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℝ × ℝ → E) {ε σ R δ CA : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hCA : 0 ≤ CA)
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχsupp : ∀ u, δ < |u| → χ u=0)
    (hA : ∀ p, absoluteTubeCond ε δ p → ‖A p‖ ≤ CA*(1+|p.1|)^(-2:ℝ))
    (hmeas : AEStronglyMeasurable (tubeWeightedAction A ε σ R j χ) (volume : Measure (ℝ × ℝ))) :
    Integrable (tubeWeightedAction A ε σ R j χ) (volume : Measure (ℝ × ℝ)) :=
  (tubeProductMajor_integrable.const_mul (tubeActionMajorConstant ε σ R CA)).mono' hmeas
    (ae_of_all _ fun p => weightedTubeAction_majorant A χ hσ hσ1 hδ hj hCA hχ hχsupp hA p)

#print axioms weightedTube_linear_decay
#print axioms tube_t_growth
#print axioms inverse_cube_product_bound
#print axioms weightedTubeAction_integrable
end Flandrin.OpposingGlobal
