module
public import WignerSupplementOneParameterActualUnitaryFlatReservedMomentDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open MeasureTheory Set Metric Complex WignerPaperISteinStreet Wigner.SupplementPV
open scoped ContDiff BigOperators ComplexConjugate ENNReal

/-- The actual product of independent one-real-coordinate
profiles. The number of coordinates is arbitrary, including zero. -/
def oneParamProductProfileDot {M : ℕ} (κ : Fin M→ℝ→ℂ) (x : Fin M→ℝ) : ℂ :=
  ∏ i,κ i (x i)

section Product
variable {M : ℕ} (κ : Fin M→ℝ→ℂ) {A : ℝ}
  (hκ : ∀ i,ScalarCancellationProfileDot 3 A (κ i))
include hκ

theorem oneParamProductProfile_smooth_dot :
    ContDiff ℝ ∞ (oneParamProductProfileDot κ) := by
  unfold oneParamProductProfileDot
  exact contDiff_prod (fun i _=>(hκ i).smooth.comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i).contDiff)

theorem oneParamProductProfile_support_dot :
    tsupport (oneParamProductProfileDot κ)⊆closedBall (0:Fin M→ℝ) 3 := by
  classical
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤3)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  apply hx
  unfold oneParamProductProfileDot
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((hκ i).vanish _ hi.le)

theorem oneParamProductProfile_norm_dot (x : Fin M→ℝ) :
    ‖oneParamProductProfileDot κ x‖≤A^M := by
  unfold oneParamProductProfileDot
  calc
    _ = ∏ i : Fin M,‖κ i (x i)‖ := norm_prod _ _
    _ ≤ ∏ _ : Fin M,A := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      (fun i _=>(hκ i).norm_bound _)
    _ = _ := by simp

theorem oneParamProductProfile_compact_dot : HasCompactSupport (oneParamProductProfileDot κ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (oneParamProductProfile_support_dot κ hκ)

theorem oneParamProductProfile_integrable_dot : Integrable (oneParamProductProfileDot κ) volume :=
  (oneParamProductProfile_smooth_dot κ hκ).continuous.integrable_of_hasCompactSupport
    (oneParamProductProfile_compact_dot κ hκ)

/-- Actual first directional Fréchet derivative of the finite
scalar product, in any direction of norm at most one. Every
factor contributes its true ordinary derivative via the same
coordinate projection; all other factors retain their values. -/
theorem oneParamProductProfile_directional_bound_dot (hA : 1≤A)
    (x v : Fin M→ℝ) (hv : ‖v‖≤1) :
    ‖fderiv ℝ (oneParamProductProfileDot κ) x v‖≤(M:ℝ)*A^(M+1) := by
  classical
  let a := fun (i : Fin M) (p : Fin M→ℝ)=>κ i (p i)
  have ha (i : Fin M) : ContDiff ℝ ∞ (a i) :=
    (hκ i).smooth.comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i).contDiff
  have hD (i : Fin M) : ‖fderiv ℝ (a i) x v‖≤A := by
    let E := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i
    have hline : HasDerivAt (fun t : ℝ=>x+t•v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hline' : HasDerivAt (fun t : ℝ=>E (x+t•v)) (E v) 0 :=
      E.hasFDerivAt.comp_hasDerivAt 0 hline
    have hf' : HasDerivAt (κ i) (deriv (κ i) (E x)) (E x) :=
      ((hκ i).smooth.differentiable (by simp) _).hasDerivAt
    have hc := hf'.scomp_of_eq 0 hline' (by simp)
    have hCLM := ((ha i).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have he : fderiv ℝ (a i) x v=(E v) • deriv (κ i) (E x) := hCLM.deriv.symm.trans hc.deriv
    rw [he,norm_smul]
    exact (mul_le_mul ((norm_le_pi_norm v i).trans hv) ((hκ i).deriv_bound _)
      (norm_nonneg _) zero_le_one).trans (by simp)
  have hP (i : Fin M) : ‖a i x‖≤A := (hκ i).norm_bound _
  change ‖fderiv ℝ (fun p=>∏ i : Fin M,a i p) x v‖≤_
  rw [fderiv_finsetProd (fun i _=>(ha i).differentiable (by simp) x)]
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin M,A^M*A := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,norm_prod]
      apply mul_le_mul _ (hD i) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hA) _)
      calc
        _ ≤ ∏ j∈(Finset.univ : Finset (Fin M)).erase i,A :=
          Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>hP j)
        _ ≤ A^M := by
          rw [Finset.prod_const]
          apply pow_le_pow_right₀ hA
          exact (Finset.card_erase_le).trans_eq (by simp)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←pow_succ]

end Product

/-- The actual flat signed inner weight factors over precisely
n*4 real scalar profiles. -/
def oneParamReserveInnerProfileDot (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ) (i : Fin (n*4)) : ℝ→ℂ :=
  oneParamSignedScalarProfileDot (oneParamIntrinsicReserveSignsDot n flip i)
    (oneParamReserveBlockProfileDot ψ χ
      ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm i).2)

theorem oneParamReserveInnerProfile_good_dot {A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    (flip : Bool) (n : ℕ) (i : Fin (n*4)) :
    ScalarCancellationProfileDot 3 A (oneParamReserveInnerProfileDot ψ χ flip n i) :=
  oneParamSignedScalarProfile_good_dot (oneParamReserveBlockProfile_good_dot hψ hχ _)
    (oneParamIntrinsicReserveSignsDot n flip i)

def oneParamReserveInnerAmplitudeBudgetDot (A : ℝ) (n : ℕ) : ℝ :=
  1+A^(n*4)+((n*4:ℕ):ℝ)*A^(n*4+1)

/-- Exact derivative and support premises of the actual uniform
TV theorem, for the actual literal signed inner weight, with no
smoothness of the group test and no further amplitude assumption. -/
theorem oneParamReserveInnerWeight_actual_budget_dot {A : ℝ} {ψ χ : ℝ→ℂ}
    (hA : 1≤A) (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    (flip : Bool) (n : ℕ) :
    let a := oneParamReserveInnerWeightDot ψ χ flip n
    let B := oneParamReserveInnerAmplitudeBudgetDot A n
    1≤B ∧ ContDiff ℝ 1 a ∧ tsupport a⊆closedBall (0:Fin (n*4)→ℝ) 3 ∧
      (∀ x,‖a x‖≤B) ∧
      (∀ x v,‖v‖≤1→‖fderiv ℝ a x v‖≤B) ∧ Integrable a volume := by
  let κ := oneParamReserveInnerProfileDot ψ χ flip n
  let B := oneParamReserveInnerAmplitudeBudgetDot A n
  have hκ := oneParamReserveInnerProfile_good_dot hψ hχ flip n
  have h0 : 0≤A^(n*4) := pow_nonneg (zero_le_one.trans hA) _
  have h1 : 0≤((n*4:ℕ):ℝ)*A^(n*4+1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hA) _)
  have hB : 1≤B := by dsimp [B,oneParamReserveInnerAmplitudeBudgetDot]; linarith
  have hB0 : A^(n*4)≤B := by dsimp [B,oneParamReserveInnerAmplitudeBudgetDot]; linarith
  have hB1 : ((n*4:ℕ):ℝ)*A^(n*4+1)≤B := by dsimp [B,oneParamReserveInnerAmplitudeBudgetDot]; linarith
  exact ⟨hB,(oneParamProductProfile_smooth_dot κ hκ).of_le (by simp),
    oneParamProductProfile_support_dot κ hκ,
    fun x=>(oneParamProductProfile_norm_dot κ hκ x).trans hB0,
    fun x v hv=>(oneParamProductProfile_directional_bound_dot κ hκ hA x v hv).trans hB1,
    oneParamProductProfile_integrable_dot κ hκ⟩

/-- Literal remaining three reserve profiles after reserving
the first fine profile. -/
def oneParamReserveSuffixProfileDot (ψ χ : ℝ→ℂ) (flip : Bool) (i : Fin 3) : ℝ→ℂ :=
  oneParamSignedScalarProfileDot (oneParamIntrinsicReserveBlockSignDot flip i.succ)
    (oneParamReserveBlockProfileDot ψ χ i.succ)

def oneParamReserveSuffixWeightDot (ψ χ : ℝ→ℂ) (flip : Bool) (z : Fin 3→ℝ) : ℂ :=
  oneParamProductProfileDot (oneParamReserveSuffixProfileDot ψ χ flip) z

theorem oneParamReserveSuffixProfile_good_dot {A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    (flip : Bool) (i : Fin 3) :
    ScalarCancellationProfileDot 3 A (oneParamReserveSuffixProfileDot ψ χ flip i) :=
  oneParamSignedScalarProfile_good_dot (oneParamReserveBlockProfile_good_dot hψ hχ _)
    (oneParamIntrinsicReserveBlockSignDot flip i.succ)

/-- Literal split of the four-slot reserve weight. No reflection
or extra measure scaling is introduced at the fine coordinate. -/
theorem oneParamReserveBlockWeight_split_dot (ψ χ : ℝ→ℂ) (flip : Bool)
    (z : Fin 3→ℝ) (t : ℝ) :
    oneParamReserveBlockWeightDot ψ χ flip (Fin.cons t z)=
      oneParamSignedScalarProfileDot (!flip) ψ t*oneParamReserveSuffixWeightDot ψ χ flip z := by
  rw [oneParamReserveBlockWeightDot,Fin.prod_univ_succ]
  simp [oneParamReserveSuffixWeightDot,oneParamProductProfileDot,oneParamReserveSuffixProfileDot,
    oneParamIntrinsicReserveBlockSignDot,oneParamReserveBlockProfileDot]

#check oneParamProductProfileDot
#print axioms oneParamProductProfileDot
#check oneParamProductProfile_smooth_dot
#print axioms oneParamProductProfile_smooth_dot
#check oneParamProductProfile_support_dot
#print axioms oneParamProductProfile_support_dot
#check oneParamProductProfile_norm_dot
#print axioms oneParamProductProfile_norm_dot
#check oneParamProductProfile_compact_dot
#print axioms oneParamProductProfile_compact_dot
#check oneParamProductProfile_integrable_dot
#print axioms oneParamProductProfile_integrable_dot
#check oneParamProductProfile_directional_bound_dot
#print axioms oneParamProductProfile_directional_bound_dot
#check oneParamReserveInnerProfileDot
#print axioms oneParamReserveInnerProfileDot
#check oneParamReserveInnerProfile_good_dot
#print axioms oneParamReserveInnerProfile_good_dot
#check oneParamReserveInnerAmplitudeBudgetDot
#print axioms oneParamReserveInnerAmplitudeBudgetDot
#check oneParamReserveInnerWeight_actual_budget_dot
#print axioms oneParamReserveInnerWeight_actual_budget_dot
#check oneParamReserveSuffixProfileDot
#print axioms oneParamReserveSuffixProfileDot
#check oneParamReserveSuffixWeightDot
#print axioms oneParamReserveSuffixWeightDot
#check oneParamReserveSuffixProfile_good_dot
#print axioms oneParamReserveSuffixProfile_good_dot
#check oneParamReserveBlockWeight_split_dot
#print axioms oneParamReserveBlockWeight_split_dot

end Wigner.Supplement51.Parametric
