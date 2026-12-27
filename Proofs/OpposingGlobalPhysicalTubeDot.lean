module
public import OpposingGlobalTubeMajorantDot
public import InverseUncutAssemblyDot
public import ShearVacuumNorm
public import ShearKernelGrowth
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

/-! Actual global Theorem 4.1 tube compression join, using author pin
522fd77c: inverse (4.3), ShearVacuum.weyl_norm (4.1) and compression
(4.4). Obtain fixed-σ absolute integrability of the weighted A4 tube,
then move the actual normalized vacuum compression through its
Bochner integral. No uniform-in-R caustic estimate is assumed as a
global fact; the final norm implication explicitly consumes the
separate Proposition 6.1 bound. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Complex Filter Set
open Wigner.Opposing.Tube
open Flandrin.InverseCutoff
open scoped Topology ComplexInnerProductSpace

abbrev PhysOp (d : ℕ) := PhysicalH d →L[ℂ] PhysicalH d

def globalShearFamily (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) : PhysOp d :=
  dampedShearOperator (paperB_pos ε) hσ p.1 p.2

theorem globalShearFamily_continuous (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (globalShearFamily d ε hσ) :=
  dampedShearOperator_continuous (d:=d) (paperB_pos ε) hσ

/-- Reuse the author's actual global D_growth and sharp physical norm.
The coefficient may depend on the fixed positive damping; it does
not purport to be a uniform caustic bound. -/
theorem fourFamily_tau_decay {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ × ℝ,
      ‖globalShearFamily 4 ε hσ p‖ ≤ C*(1+|p.1|)^(-2:ℝ) := by
  obtain ⟨c,hc,hg⟩ := Flandrin.Shear.D_growth (paperB_pos ε) hσ hε
  refine ⟨c^2,sq_pos_of_ne_zero hc.ne',?_⟩
  intro p
  let x := (p.1+p.2/ε)/2
  let y := (p.1-p.2/ε)/2
  have hxy : x+y=p.1 := by unfold x y; ring
  have hdiff : ε*(x-y)=p.2 := by unfold x y; field_simp [hε.ne'] <;> ring
  let r := Flandrin.Shear.D (paperB ε) (Flandrin.Shear.dampFreq σ p.1) p.2+
    2*Real.sqrt (paperB ε)*σ
  have hr : 0 < r := by
    unfold r
    exact add_pos_of_pos_of_nonneg (Flandrin.Shear.D_pos (paperB_pos ε) (by simpa using hσ) p.2) (by positivity)
  have hU : 0 < 1+|p.1| := by positivity
  have hUle : 1+|p.1| ≤ c*r := by
    have h₁ := hg x y
    rw [hxy,hdiff] at h₁
    change 1+|x|+|y| ≤ c*r at h₁
    have h₂ : |p.1| ≤ |x|+|y| := by rw [← hxy]; exact abs_add_le _ _
    linarith
  have hi : r⁻¹ ≤ c*(1+|p.1|)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hU,inv_mul_eq_div,div_le_iff₀ hr]
    exact hUle
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hi 2
  rw [mul_pow] at hp
  unfold globalShearFamily
  rw [dampedShear_exact,ShearVacuum.weyl_norm,Shear.dampFreq_re]
  change r^(-(4:ℝ)/2) ≤ c^2*(1+|p.1|)^(-2:ℝ)
  rw [show -(4:ℝ)/2= -2 by norm_num,Real.rpow_neg hr.le,Real.rpow_neg hU.le,
    Real.rpow_two,Real.rpow_two,← inv_pow,← inv_pow]
  exact hp

theorem globalDelta_slit {ε σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) :
    delta (shearB ε) (frequency σ p.1) p.2 ∈ Complex.slitPlane := by
  have hb : 0 < shearB ε := zero_lt_one.trans_le (shearB_one_le ε)
  rw [Complex.mem_slitPlane_iff]
  by_cases ht : p.1=0
  · left
    rw [delta_re,ht]
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,sub_zero]
    positivity
  · right
    rw [delta_im]
    exact mul_ne_zero ht (by positivity)

theorem globalTubeWeight_continuous {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (R : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => tubeWeight ε σ p.1 p.2 R j) := by
  have hD : Continuous (fun p : ℝ × ℝ => denominator ε (frequency σ p.1) p.2) := by
    unfold denominator frequency; fun_prop
  have hDne (p : ℝ × ℝ) : (Real.pi:ℂ)*denominator ε (frequency σ p.1) p.2 ≠ 0 := by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact angularDenominator_ne hε hσ p.1 p.2
  have hΔ : Continuous (fun p : ℝ × ℝ => delta (shearB ε) (frequency σ p.1) p.2) := by
    unfold delta frequency; fun_prop
  have hp : Continuous (fun p : ℝ × ℝ =>
      delta (shearB ε) (frequency σ p.1) p.2 ^ ((j:ℂ)/2)) := by
    exact hΔ.cpow continuous_const (globalDelta_slit hσ)
  have he : Continuous (fun p : ℝ × ℝ => (ε:ℂ)*Complex.exp (frequency σ p.1*(R:ℂ))) := by
    unfold frequency; fun_prop
  exact (he.mul hp).div (continuous_const.mul hD) hDne

theorem tubeCoordinate_continuous (ε : ℝ) : Continuous (tubeCoordinate ε) := by
  unfold tubeCoordinate Wigner.Opposing.Tube.center; fun_prop

theorem weightedPhysicalTube_continuous (d : ℕ) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (R : ℝ) (j : ℕ) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    Continuous (tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ) := by
  have hc : Continuous (fun p : ℝ × ℝ => ((χ (tubeCoordinate ε p):ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (hχ.comp (tubeCoordinate_continuous ε))
  exact hc.smul ((globalTubeWeight_continuous hε hσ R j).smul
    (globalShearFamily_continuous d ε hσ))

/-- This is the exact fixed-positive-damping four-dimensional weighted
tube of Proposition 6.1, now with absolute integrability proved.
It uses the actual Weyl operator norm identity. -/
theorem weightedPhysicalTube_integrable_four {ε σ R δ : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχc : Continuous χ) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) :
    Integrable (tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ)
      (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨C,hC,hA⟩ := fourFamily_tau_decay hε hσ
  exact weightedTubeAction_integrable (globalShearFamily 4 ε hσ) χ hσ hσ1 hδ hj hC.le
    hχ hχsupp (fun p _=>hA p) (weightedPhysicalTube_continuous 4 hε hσ R j hχc).aestronglyMeasurable

section Compression
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Composition with a fixed ket embedding and its adjoint is a
continuous complex-linear map on the Banach space of operators. -/
def compressMap (J : H →L[ℂ] K) : (K →L[ℂ] K) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H K H J.adjoint).comp
    ((ContinuousLinearMap.compL ℂ H K K).flip J)

theorem compressMap_apply (J : H →L[ℂ] K) (T : K →L[ℂ] K) :
    compressMap J T = J.adjoint.comp (T.comp J) := by
  rfl

theorem compressMap_norm_le (J : H →L[ℂ] K) (hJ : ‖J‖ ≤ 1) (T : K →L[ℂ] K) :
    ‖compressMap J T‖ ≤ ‖T‖ := by
  have hAdj : ‖J.adjoint‖ = ‖J‖ := ContinuousLinearMap.adjoint.norm_map J
  rw [compressMap_apply]
  calc
    _ ≤ ‖J.adjoint‖*‖T.comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖J.adjoint‖*(‖T‖*‖J‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [hAdj]
      have h := mul_le_of_le_one_right (norm_nonneg T) hJ
      exact (mul_le_of_le_one_left (by positivity) hJ).trans h

theorem compressMap_integral (J : H →L[ℂ] K) (A : ℝ × ℝ → K →L[ℂ] K)
    (hA : Integrable A (volume : Measure (ℝ × ℝ))) :
    (∫ p, compressMap J (A p)) = compressMap J (∫ p, A p) :=
  (compressMap J).integral_comp_comm hA

end Compression

/-- Same normalization as Prop 6.1, namely epsilon/pi before the
angular integral. The final Eq.4.3 coefficient will be 1/(2*pi)
times this normalized tube integral. -/
def physicalTubeFamily (d : ℕ) (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (χ : ℝ → ℝ) (p : ℝ × ℝ) : PhysOp d :=
  ((χ (tubeCoordinate ε p):ℝ):ℂ) • (((ε/Real.pi:ℝ):ℂ) • angularUncutOperator ε R hσ p)

theorem tubeWeight_exact_factor (ε σ R : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    tubeWeight ε σ p.1 p.2 R n =
      ((ε/Real.pi:ℝ):ℂ)*angularUncutWeight ε σ R p*
        (ShearVacuum.determinant (paperB ε) (Shear.dampFreq σ p.1) p.2)^((n:ℂ)/2) := by
  unfold tubeWeight angularUncutWeight angularDenominator shearZ frequency
    delta denominator shearB paperB ShearVacuum.determinant Shear.dampFreq
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem physicalFamily_compression (d n : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) :
    globalShearFamily d ε hσ p =
      compressMap (ShearVacuum.embed d n).toContinuousLinearMap
        ((ShearVacuum.determinant (paperB ε) (Shear.dampFreq σ p.1) p.2)^((n:ℂ)/2) •
          globalShearFamily (d+n) ε hσ p) := by
  unfold globalShearFamily
  rw [compressMap_apply,dampedShear_exact,dampedShear_exact]
  exact ShearVacuum.compression d n (paperB_pos ε) (by simpa using hσ) p.2

theorem physicalTubeFamily_compression (d n : ℕ) (ε R : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (χ : ℝ → ℝ) (p : ℝ × ℝ) :
    physicalTubeFamily d ε R hσ χ p =
      compressMap (ShearVacuum.embed d n).toContinuousLinearMap
        (tubeWeightedAction (globalShearFamily (d+n) ε hσ) ε σ R n χ p) := by
  unfold physicalTubeFamily tubeWeightedAction
  rw [tubeWeight_exact_factor]
  let J := (ShearVacuum.embed d n).toContinuousLinearMap
  let w := (ShearVacuum.determinant (paperB ε) (Shear.dampFreq σ p.1) p.2)^((n:ℂ)/2)
  let a := ((ε/Real.pi:ℝ):ℂ)*angularUncutWeight ε σ R p
  let z := ((χ (tubeCoordinate ε p):ℝ):ℂ)
  change z • (((ε/Real.pi:ℝ):ℂ) • angularUncutOperator ε R hσ p) =
    compressMap J (z • ((a*w) • globalShearFamily (d+n) ε hσ p))
  have he : ((ε/Real.pi:ℝ):ℂ) • angularUncutOperator ε R hσ p =
      a • globalShearFamily d ε hσ p := by
    unfold angularUncutOperator globalShearFamily a
    rw [smul_smul]
  rw [he,physicalFamily_compression d n ε hσ p]
  simp only [J,w,map_smul,smul_smul]

/-- Interchange the actual vacuum compression with the full weighted
Bochner tube integral. The dimensions are d+n=4 and n≤2, exactly the
paper's j∈{0,1,2}. The absolute integrability proof is load-bearing. -/
theorem physicalTube_integral_compression {d n : ℕ} (h4 : d+n=4) (hn : n ≤ 2)
    {ε σ R δ : ℝ} (χ : ℝ → ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hχc : Continuous χ)
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχsupp : ∀ u, δ < |u| → χ u=0) :
    (∫ p : ℝ × ℝ, physicalTubeFamily d ε R hσ χ p) =
      compressMap (ShearVacuum.embed d n).toContinuousLinearMap
        (∫ p : ℝ × ℝ, tubeWeightedAction (globalShearFamily (d+n) ε hσ) ε σ R n χ p) := by
  have hi : Integrable (tubeWeightedAction (globalShearFamily (d+n) ε hσ) ε σ R n χ)
      (volume : Measure (ℝ × ℝ)) := by
    rw [h4]
    exact weightedPhysicalTube_integrable_four χ hε hσ hσ1 hδ hn hχc hχ hχsupp
  simp_rw [physicalTubeFamily_compression d n ε R hσ χ]
  exact compressMap_integral _ _ hi

theorem physicalTube_integral_bound {d n : ℕ} (h4 : d+n=4) (hn : n ≤ 2)
    {ε σ R δ CT : ℝ} (χ : ℝ → ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hδ : δ ≤ 1/(16*shearB ε)) (hχc : Continuous χ)
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχsupp : ∀ u, δ < |u| → χ u=0)
    (hTube : ‖∫ p : ℝ × ℝ, tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R n χ p‖ ≤ CT) :
    ‖∫ p : ℝ × ℝ, physicalTubeFamily d ε R hσ χ p‖ ≤ CT := by
  rw [physicalTube_integral_compression h4 hn χ hε hσ hσ1 hδ hχc hχ hχsupp]
  apply (compressMap_norm_le _ (LinearIsometry.norm_toContinuousLinearMap_le _) _).trans
  rw [h4]
  exact hTube

#print axioms fourFamily_tau_decay
#print axioms weightedPhysicalTube_integrable_four
#print axioms compressMap_integral
#print axioms physicalTube_integral_compression
#print axioms physicalTube_integral_bound
end Flandrin.OpposingGlobal
