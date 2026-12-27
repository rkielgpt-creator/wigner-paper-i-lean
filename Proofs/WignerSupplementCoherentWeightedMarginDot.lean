module
public import WignerSupplementCoherentOriginDot
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
/-! Supplement (5.4): exact strict Gaussian decay margin after the
paper's two distinct oscillator exponential weights. This uses the
actual resolvent and physical normalized packet quadratic exponent;
it is not an abstract assumption of a Hilbert--Schmidt kernel. -/
open Complex MeasureTheory Matrix
open scoped Topology Matrix BigOperators ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

def coherentSqSumDot {d:ℕ} (z:Fin d→ℂ) : ℝ := ∑ i,‖z i‖^2

theorem coherentSqSum_nonneg_dot {d:ℕ} (z:Fin d→ℂ) : 0 ≤ coherentSqSumDot z := by
  unfold coherentSqSumDot
  positivity

theorem coherentSqSum_scale_dot {d:ℕ} (a:ℝ) (z:Fin d→ℂ) :
    coherentSqSumDot (fun i=>(a:ℂ)*z i)=a^2*coherentSqSumDot z := by
  unfold coherentSqSumDot
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [Finset.mul_sum]

theorem coherentParam_norm_sq_dot {d:ℕ} (z:Fin d→ℂ) (i:Fin d) :
    ‖coherentParamDot z i‖^2=‖z i‖^2/2 := by
  rw [coherentParamDot,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem rawPacketLinear_normSq_dot {d:ℕ} (z w:Fin d→ℂ) :
    ∑ i:IndexP d,‖rawPacketLinearDot (coherentParamDot z) (coherentParamDot w) i‖^2 =
      4*(coherentSqSumDot z+coherentSqSumDot w) := by
  rw [Fintype.sum_sum_type]
  simp only [rawPacketLinearDot,Sum.elim_inl,Sum.elim_inr,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_natCast,show ‖(2:ℂ)‖=2 by norm_num,mul_pow]
  rw [←Finset.sum_add_distrib,coherentSqSumDot,coherentSqSumDot,←Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp := parallelogram_law_with_norm ℂ (coherentParamDot z i) (conj (coherentParamDot w i))
  rw [norm_sub_rev (conj (coherentParamDot w i)) (coherentParamDot z i)]
  rw [norm_conj] at hp
  have hz := coherentParam_norm_sq_dot z i
  have hw := coherentParam_norm_sq_dot w i
  nlinarith

theorem complex_bilinear_entry_bound_dot {ι:Type*} [Fintype ι]
    (A:Matrix ι ι ℂ) (c:ι→ℂ) {ε:ℝ} (hε:0≤ε) (h:∀ i j,‖A i j‖≤ε) :
    ‖c⬝ᵥ(A*ᵥc)‖ ≤ ε*(Fintype.card ι)*(∑ i,‖c i‖^2) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i,∑ j,‖c i*(A i j*c j)‖ :=
      Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i,∑ j,ε*(‖c i‖^2+‖c j‖^2)/2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul]
      calc
        _ ≤ ‖c i‖*(ε*‖c j‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)) (norm_nonneg _)
        _ = ε*(‖c i‖*‖c j‖) := by ring
        _ ≤ _ := by
          have hh : ‖c i‖*‖c j‖ ≤ (‖c i‖^2+‖c j‖^2)/2 :=
            by nlinarith [sq_nonneg (‖c i‖-‖c j‖)]
          simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hh hε
    _ = _ := by
      simp only [mul_add,add_div,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,←Finset.sum_div,←Finset.mul_sum]
      ring

theorem coherentQuadraticExponent_difference_dot {d:ℕ}
    (L:Matrix (IndexP d) (IndexP d) ℝ) (z w:Fin d→ℂ) :
    coherentQuadraticExponentDot L z w -
      coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ) z w =
      ((rawPacketLinearDot (coherentParamDot z) (coherentParamDot w))⬝ᵥ
        ((gaussianResolventDot L-1)*ᵥ(rawPacketLinearDot (coherentParamDot z) (coherentParamDot w))))/4 := by
  unfold coherentQuadraticExponentDot
  simp only [gaussianResolvent_zero_dot,Matrix.sub_mulVec,dotProduct_sub]
  ring

theorem coherentQuadraticExponent_difference_bound_dot {d:ℕ}
    (L:Matrix (IndexP d) (IndexP d) ℝ) (z w:Fin d→ℂ)
    {ε:ℝ} (hε:0≤ε) (hL:∀ i j,‖(gaussianResolventDot L-1) i j‖≤ε) :
    ‖coherentQuadraticExponentDot L z w -
      coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ) z w‖ ≤
        ε*(Fintype.card (IndexP d))*(coherentSqSumDot z+coherentSqSumDot w) := by
  rw [coherentQuadraticExponent_difference_dot,norm_div]
  have hb := complex_bilinear_entry_bound_dot (gaussianResolventDot L-1)
    (rawPacketLinearDot (coherentParamDot z) (coherentParamDot w)) hε hL
  rw [rawPacketLinear_normSq_dot] at hb
  calc
    _ ≤ ε*(Fintype.card (IndexP d))*(4*(coherentSqSumDot z+coherentSqSumDot w))/4 := by
      simpa using div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ)≤4)
    _ = _ := by ring

theorem coherentCross_re_bound_dot {d:ℕ} (z w:Fin d→ℂ) :
    (∑ i,z i*conj (w i)).re ≤ (coherentSqSumDot z+coherentSqSumDot w)/2 := by
  rw [Complex.re_sum,coherentSqSumDot,coherentSqSumDot,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖z i*conj (w i)‖ := Complex.re_le_norm _
    _ = ‖z i‖*‖w i‖ := by simp [norm_mul,norm_conj]
    _ ≤ _ := by nlinarith [sq_nonneg (‖z i‖-‖w i‖)]

def weightedCoherentLeftDot {d:ℕ} (a:ℝ) (z:Fin d→ℂ) : Fin d→ℂ :=
  fun i=>(Real.exp (2*a):ℂ)*z i
def weightedCoherentRightDot {d:ℕ} (a:ℝ) (w:Fin d→ℂ) : Fin d→ℂ :=
  fun i=>(Real.exp (-4*a):ℂ)*w i

def weightedCoherentQ0Dot (a:ℝ) : ℝ := Real.exp (-2*a)
def weightedCoherentQDot (a:ℝ) : ℝ := (1+weightedCoherentQ0Dot a)/2

theorem weightedCoherentQ_bounds_dot {a:ℝ} (ha:0<a) :
    0 < weightedCoherentQ0Dot a ∧ weightedCoherentQ0Dot a < weightedCoherentQDot a ∧
      weightedCoherentQDot a < 1 := by
  have h : Real.exp (-2*a)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  unfold weightedCoherentQDot weightedCoherentQ0Dot
  exact ⟨Real.exp_pos _,by linarith,by linarith⟩

theorem weightedCoherent_origin_re_dot {d:ℕ} (a:ℝ) (z w:Fin d→ℂ) :
    (coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ)
      (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)).re ≤
        weightedCoherentQ0Dot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  rw [coherentQuadraticExponent_zero_dot]
  have he : (∑ i,weightedCoherentLeftDot a z i * conj (weightedCoherentRightDot a w i)) =
      (weightedCoherentQ0Dot a:ℂ)*(∑ i,z i*conj (w i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightedCoherentLeftDot,weightedCoherentRightDot,map_mul,Complex.conj_ofReal]
    have hh : Real.exp (2*a)*Real.exp (-4*a)=weightedCoherentQ0Dot a := by
      rw [←Real.exp_add,weightedCoherentQ0Dot]
      congr 1
      ring
    have hh' : (Real.exp (2*a):ℂ)*(Real.exp (-4*a):ℂ)=(weightedCoherentQ0Dot a:ℂ) := by
      exact_mod_cast hh
    calc
      _ = ((Real.exp (2*a):ℂ)*(Real.exp (-4*a):ℂ))*(z i*conj (w i)) := by ring
      _ = _ := by rw [hh']
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (mul_le_mul_of_nonneg_left (coherentCross_re_bound_dot z w)
    (Real.exp_nonneg _)).trans_eq (by unfold weightedCoherentQ0Dot; ring)

theorem weightedCoherent_sqSum_bound_dot {d:ℕ} {a:ℝ} (ha:0<a) (z w:Fin d→ℂ) :
    coherentSqSumDot (weightedCoherentLeftDot a z)+
      coherentSqSumDot (weightedCoherentRightDot a w) ≤
        Real.exp (4*a)*(coherentSqSumDot z+coherentSqSumDot w) := by
  unfold weightedCoherentLeftDot weightedCoherentRightDot
  rw [coherentSqSum_scale_dot,coherentSqSum_scale_dot,←Real.exp_natCast_mul,←Real.exp_natCast_mul]
  norm_num only [Nat.cast_ofNat]
  have h : Real.exp (-8*a) ≤ Real.exp (4*a) := Real.exp_le_exp.mpr (by linarith)
  have h1 := coherentSqSum_nonneg_dot z
  have h2 := coherentSqSum_nonneg_dot w
  rw [show 2*(2*a)=4*a by ring,show 2*(-4*a)=-8*a by ring]
  rw [mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right h h2) _

theorem weightedCoherent_entryRadius_dot (d:ℕ) {a:ℝ} (ha:0<a) :
    ∃ ε:ℝ,0<ε ∧
      ε*(Fintype.card (IndexP d))*Real.exp (4*a) ≤
        (weightedCoherentQDot a-weightedCoherentQ0Dot a)/2 := by
  have hq := (weightedCoherentQ_bounds_dot ha).2.1
  let G := (Fintype.card (IndexP d):ℝ)*Real.exp (4*a)
  have hG : 0≤G := by dsimp [G]; positivity
  let ε := (weightedCoherentQDot a-weightedCoherentQ0Dot a)/(2*(G+1))
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  rw [mul_assoc]
  change ε*G ≤ _
  have h : ε*G ≤ ε*(G+1) := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [ε]; positivity)
  calc
    _ ≤ _ := h
    _ = _ := by dsimp [ε]; field_simp

/-- The necessary strict margin in the actual weighted kernel,
uniform in all z,w, once the resolvent entry radius is met. -/
theorem weightedCoherent_margin_dot {d:ℕ} {a ε:ℝ} (ha:0<a) (hε:0≤ε)
    (hsmall : ε*(Fintype.card (IndexP d))*Real.exp (4*a) ≤
        (weightedCoherentQDot a-weightedCoherentQ0Dot a)/2)
    (L:Matrix (IndexP d) (IndexP d) ℝ)
    (hL:∀ i j,‖(gaussianResolventDot L-1) i j‖≤ε) (z w:Fin d→ℂ) :
    (coherentQuadraticExponentDot L (weightedCoherentLeftDot a z)
      (weightedCoherentRightDot a w)).re ≤
        weightedCoherentQDot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  let z' := weightedCoherentLeftDot a z
  let w' := weightedCoherentRightDot a w
  have hE := coherentQuadraticExponent_difference_bound_dot L z' w' hε hL
  have h0 := weightedCoherent_origin_re_dot a z w
  have hS := weightedCoherent_sqSum_bound_dot ha z w
  have hsum : 0 ≤ coherentSqSumDot z+coherentSqSumDot w :=
    add_nonneg (coherentSqSum_nonneg_dot z) (coherentSqSum_nonneg_dot w)
  have hdiff : (coherentQuadraticExponentDot L z' w' -
      coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ) z' w').re ≤
      (weightedCoherentQDot a-weightedCoherentQ0Dot a)/2*
        (coherentSqSumDot z+coherentSqSumDot w) := by
    calc
      _ ≤ ‖coherentQuadraticExponentDot L z' w' -
          coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ) z' w'‖ :=
        Complex.re_le_norm _
      _ ≤ _ := hE
      _ ≤ ε*(Fintype.card (IndexP d))*(Real.exp (4*a)*(coherentSqSumDot z+coherentSqSumDot w)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (ε*(Fintype.card (IndexP d))*Real.exp (4*a))*(coherentSqSumDot z+coherentSqSumDot w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hsum
  change _ ≤ _ at h0
  simp only [Complex.sub_re] at hdiff
  dsimp [z',w'] at hdiff
  linarith

theorem gaussianComplexMatrix_continuous_weightedBand_dot (d:ℕ) :
    Continuous (gaussianComplexMatrixDot : Matrix (IndexP d) (IndexP d) ℝ →
      Matrix (IndexP d) (IndexP d) ℂ) := by
  unfold gaussianComplexMatrixDot realComplexMatrixDot
  apply continuous_const.add
  apply continuous_matrix
  intro i j
  simp only [Matrix.smul_apply, Matrix.map_apply]
  exact (Complex.continuous_ofReal.comp (show Continuous (fun M : Matrix (IndexP d) (IndexP d) ℝ => M i j) by fun_prop)).const_smul Complex.I

theorem gaussianComplexMatrix_zero_weightedBand_dot (d:ℕ) :
    gaussianComplexMatrixDot (0:Matrix (IndexP d) (IndexP d) ℝ)=1 := by
  simp [gaussianComplexMatrixDot,realComplexMatrixDot]

theorem gaussianResolvent_contAt_zero_dot (d:ℕ) :
    ContinuousAt (gaussianResolventDot : Matrix (IndexP d) (IndexP d) ℝ →
      Matrix (IndexP d) (IndexP d) ℂ) 0 := by
  let X := (1:Matrix (IndexP d) (IndexP d) ℂ)
  have hi : ContinuousAt Ring.inverse X.det := by
    rw [show X.det=1 by simp [X]]
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext (fun x => Ring.inverse_eq_inv x)]
    exact
      (continuousAt_inv₀ (show (1:ℂ)≠0 by norm_num))
  have h := continuousAt_matrix_inv X hi
  have hM := (gaussianComplexMatrix_continuous_weightedBand_dot d).continuousAt (x:=0)
  exact h.comp_of_eq hM (show gaussianComplexMatrixDot (0:Matrix (IndexP d) (IndexP d) ℝ)=X by
    exact gaussianComplexMatrix_zero_weightedBand_dot d)

theorem coherentResolvent_neighborhood_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) {ε:ℝ} (hε:0<ε) :
    ∃ r:ℝ,0<r ∧ ∀ x y:ℝ, |x|≤r → |y|≤r →
      ∀ i j, ‖(gaussianResolventDot (x•P+y•Q)-1) i j‖≤ε := by
  let L : ℝ×ℝ → Matrix (IndexP d) (IndexP d) ℝ := fun p => p.1•P+p.2•Q
  have hL : Continuous L := by fun_prop
  have h0 : L 0=0 := by simp [L]
  have hR : ContinuousAt (fun p => gaussianResolventDot (L p)-1) (0:ℝ×ℝ) := by
    have hcomp := (gaussianResolvent_contAt_zero_dot d).comp_of_eq hL.continuousAt h0
    exact hcomp.sub continuousAt_const
  have he (i j:IndexP d) : ∀ᶠ p in 𝓝 (0:ℝ×ℝ), ‖(gaussianResolventDot (L p)-1) i j‖<ε := by
    have hc : Continuous (fun M : Matrix (IndexP d) (IndexP d) ℂ => ‖M i j‖) := by fun_prop
    have h := hc.continuousAt.comp hR
    have hz : ‖(gaussianResolventDot (L 0)-1) i j‖=0 := by
      rw [h0,gaussianResolvent_zero_dot,sub_self]; simp
    exact h.eventually (show ∀ᶠ a : ℝ in 𝓝 ‖(gaussianResolventDot (L 0)-1) i j‖, a < ε by rw [hz]; exact gt_mem_nhds hε)
  have h := Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (he i))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,by positivity,?_⟩
  intro x y hx hy i j
  have hp : dist (x,y) (0:ℝ×ℝ)<r := by
    simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff]
    constructor <;> linarith
  exact (hr' hp i j).le

/-- Exact small-square strict Gaussian margin of the manuscript,
with a dimension-dependent radius but uniform packet parameters. -/
theorem weightedCoherent_margin_small_square_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    {a:ℝ} (ha:0<a) :
    ∃ r:ℝ,0<r ∧ ∀ x y:ℝ, |x|≤r → |y|≤r → ∀ z w:Fin d→ℂ,
      (coherentQuadraticExponentDot (x•P+y•Q) (weightedCoherentLeftDot a z)
        (weightedCoherentRightDot a w)).re ≤
        weightedCoherentQDot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  obtain ⟨ε,hε,hεB⟩ := weightedCoherent_entryRadius_dot d ha
  obtain ⟨r,hr,hR⟩ := coherentResolvent_neighborhood_dot P Q hε
  exact ⟨r,hr,fun x y hx hy z w =>
    weightedCoherent_margin_dot ha hε.le hεB _ (hR x y hx hy) z w⟩

#print axioms gaussianResolvent_contAt_zero_dot
#print axioms coherentResolvent_neighborhood_dot
#print axioms weightedCoherent_margin_small_square_dot

/-- The physical packet argument is linear in the first packet,
conjugate-linear in the second. For the output-high band, the
roles of the manuscript's holomorphic and antiholomorphic
coordinates are correspondingly reversed. The strict margin is
identical. -/
theorem weightedCoherent_swapped_origin_re_dot {d:ℕ} (a:ℝ) (z w:Fin d→ℂ) :
    (coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ)
      (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)).re ≤
        weightedCoherentQ0Dot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  have h := weightedCoherent_origin_re_dot a w z
  rw [coherentQuadraticExponent_zero_dot] at h ⊢
  have he : (∑ i,weightedCoherentRightDot a z i*conj (weightedCoherentLeftDot a w i)) =
      conj (∑ i,weightedCoherentLeftDot a w i*conj (weightedCoherentRightDot a z i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [he,Complex.conj_re]
  simpa [add_comm] using h

theorem weightedCoherent_swapped_margin_dot {d:ℕ} {a ε:ℝ} (ha:0<a) (hε:0≤ε)
    (hsmall : ε*(Fintype.card (IndexP d))*Real.exp (4*a) ≤
        (weightedCoherentQDot a-weightedCoherentQ0Dot a)/2)
    (L:Matrix (IndexP d) (IndexP d) ℝ)
    (hL:∀ i j,‖(gaussianResolventDot L-1) i j‖≤ε) (z w:Fin d→ℂ) :
    (coherentQuadraticExponentDot L (weightedCoherentRightDot a z)
      (weightedCoherentLeftDot a w)).re ≤
        weightedCoherentQDot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  have hE := coherentQuadraticExponent_difference_bound_dot L
    (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w) hε hL
  have h0 := weightedCoherent_swapped_origin_re_dot a z w
  have hS : coherentSqSumDot (weightedCoherentRightDot a z)+
      coherentSqSumDot (weightedCoherentLeftDot a w) ≤
        Real.exp (4*a)*(coherentSqSumDot z+coherentSqSumDot w) := by
    simpa [add_comm] using weightedCoherent_sqSum_bound_dot ha w z
  have hsum : 0 ≤ coherentSqSumDot z+coherentSqSumDot w :=
    add_nonneg (coherentSqSum_nonneg_dot z) (coherentSqSum_nonneg_dot w)
  have hdiff : (coherentQuadraticExponentDot L (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w) -
      coherentQuadraticExponentDot (0:Matrix (IndexP d) (IndexP d) ℝ)
        (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)).re ≤
      (weightedCoherentQDot a-weightedCoherentQ0Dot a)/2*
        (coherentSqSumDot z+coherentSqSumDot w) := by
    apply (Complex.re_le_norm _).trans
    apply hE.trans
    calc
      _ ≤ ε*(Fintype.card (IndexP d))*(Real.exp (4*a)*(coherentSqSumDot z+coherentSqSumDot w)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (ε*(Fintype.card (IndexP d))*Real.exp (4*a))*(coherentSqSumDot z+coherentSqSumDot w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hsum
  simp only [Complex.sub_re] at hdiff
  linarith

theorem weightedCoherent_both_margins_small_square_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    {a:ℝ} (ha:0<a) :
    ∃ r:ℝ,0<r ∧ ∀ x y:ℝ, |x|≤r → |y|≤r → ∀ z w:Fin d→ℂ,
      (coherentQuadraticExponentDot (x•P+y•Q) (weightedCoherentLeftDot a z)
        (weightedCoherentRightDot a w)).re ≤
        weightedCoherentQDot a*(coherentSqSumDot z+coherentSqSumDot w)/2 ∧
      (coherentQuadraticExponentDot (x•P+y•Q) (weightedCoherentRightDot a z)
        (weightedCoherentLeftDot a w)).re ≤
        weightedCoherentQDot a*(coherentSqSumDot z+coherentSqSumDot w)/2 := by
  obtain ⟨ε,hε,hεB⟩ := weightedCoherent_entryRadius_dot d ha
  obtain ⟨r,hr,hR⟩ := coherentResolvent_neighborhood_dot P Q hε
  exact ⟨r,hr,fun x y hx hy z w =>
    ⟨weightedCoherent_margin_dot ha hε.le hεB _ (hR x y hx hy) z w,
      weightedCoherent_swapped_margin_dot ha hε.le hεB _ (hR x y hx hy) z w⟩⟩

#print axioms weightedCoherent_swapped_origin_re_dot
#print axioms weightedCoherent_swapped_margin_dot
#print axioms weightedCoherent_both_margins_small_square_dot

#print axioms rawPacketLinear_normSq_dot
#print axioms complex_bilinear_entry_bound_dot
#print axioms coherentQuadraticExponent_difference_bound_dot
#print axioms weightedCoherent_origin_re_dot
#print axioms weightedCoherent_sqSum_bound_dot
#print axioms weightedCoherent_entryRadius_dot
#print axioms weightedCoherent_margin_dot

end Wigner.SupplementPV
