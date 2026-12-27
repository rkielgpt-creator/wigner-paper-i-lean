module
public import WignerSupplementGeneralStreetReservedDifferenceInputDot

@[expose] public section

/-! The actual repeated inner word's scalar amplitude, for arbitrary
N independent four-factor blocks and both adjoint orders. There are
exactly 8N real scalar profile factors. Reuse the native scalar
profile pattern after a simultaneous conjugation when flip=true.
All directional derivative bounds refer to the actual parameter
space, not to a formal product or a flattened proxy of the word. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory Set Metric Complex
open scoped ENNReal ContDiff BigOperators ComplexConjugate

abbrev GeneralStreetInnerParamDot (N : ℕ) := Fin N→GeneralStreetBlockParamDot
abbrev GeneralStreetInnerScalarIndexDot (N : ℕ) := Fin N×Fin 4×Bool

def generalStreetInnerScalarExtractDot {N : ℕ} (k : GeneralStreetInnerScalarIndexDot N) :
    GeneralStreetInnerParamDot N →L[ℝ] ℝ :=
  (if k.2.2 then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ×ℝ) k.2.1).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>GeneralStreetBlockParamDot) k.1))

theorem generalStreetInnerScalarExtract_apply_dot {N : ℕ} (k : GeneralStreetInnerScalarIndexDot N)
    (p : GeneralStreetInnerParamDot N) :
    generalStreetInnerScalarExtractDot k p =
      if k.2.2 then (p k.1 k.2.1).2 else (p k.1 k.2.1).1 := by
  rcases k with ⟨i,j,b⟩
  cases b <;> simp [generalStreetInnerScalarExtractDot,ContinuousLinearMap.comp_apply]

theorem generalStreetInnerScalarExtract_norm_dot {N : ℕ} (k : GeneralStreetInnerScalarIndexDot N)
    (p : GeneralStreetInnerParamDot N) : ‖generalStreetInnerScalarExtractDot k p‖≤‖p‖ := by
  rw [generalStreetInnerScalarExtract_apply_dot]
  have h : ‖p k.1 k.2.1‖≤‖p‖ := (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  split
  · exact (norm_snd_le _).trans h
  · exact (norm_fst_le _).trans h

theorem generalStreetInnerScalarExtract_all_norm_dot {N : ℕ} (p : GeneralStreetInnerParamDot N)
    (R : ℝ) (hR : 0≤R)
    (h : ∀ k : GeneralStreetInnerScalarIndexDot N,‖generalStreetInnerScalarExtractDot k p‖≤R) :
    ‖p‖≤R := by
  cases N with
  | zero =>
    rw [show p=0 from Subsingleton.elim _ _,norm_zero]
    exact hR
  | succ N =>
    simp only [pi_norm_le_iff_of_nonempty,norm_prod_le_iff]
    intro i j
    exact ⟨by simpa [generalStreetInnerScalarExtract_apply_dot] using h (i,j,false),
      by simpa [generalStreetInnerScalarExtract_apply_dot] using h (i,j,true)⟩

def generalStreetInnerScalarProfileDot (ψ χ : MaskIndex→ℝ→ℂ) (i j : MaskIndex)
    (flip : Bool) {N : ℕ} (k : GeneralStreetInnerScalarIndexDot N) : ℝ→ℂ :=
  fullScalarProfileDot (generalStreetFlipProfileDot flip (ψ i))
    (generalStreetFlipProfileDot flip (χ i)) (generalStreetFlipProfileDot flip (ψ j))
    (generalStreetFlipProfileDot flip (χ j)) (0,0,k.2.1,k.2.2)

private theorem generalStreetInnerFlipProfile_good_dot {R A : ℝ} {f : ℝ→ℂ}
    (h : ScalarCancellationProfileDot R A f) (flip : Bool) :
    ScalarCancellationProfileDot R A (generalStreetFlipProfileDot flip f) := by
  cases flip
  · exact h
  · exact h.conj

theorem generalStreetInnerScalarProfile_good_dot {ψ χ : MaskIndex→ℝ→ℂ} {i j : MaskIndex}
    {R A : ℝ} (hψi : ScalarCancellationProfileDot R A (ψ i))
    (hχi : ScalarCancellationProfileDot R A (χ i))
    (hψj : ScalarCancellationProfileDot R A (ψ j))
    (hχj : ScalarCancellationProfileDot R A (χ j))
    (flip : Bool) {N : ℕ} (k : GeneralStreetInnerScalarIndexDot N) :
    ScalarCancellationProfileDot R A (generalStreetInnerScalarProfileDot ψ χ i j flip k) :=
  fullScalarProfile_cancelling_dot (generalStreetInnerFlipProfile_good_dot hψi flip)
    (generalStreetInnerFlipProfile_good_dot hχi flip) (generalStreetInnerFlipProfile_good_dot hψj flip)
    (generalStreetInnerFlipProfile_good_dot hχj flip) (0,0,k.2.1,k.2.2)

private theorem generalStreetNativeScalarProfile_pair_dot (f g u v : ℝ→ℂ)
    (k : Fin 4) (p : ℝ×ℝ) :
    (∏ b : Bool, fullScalarProfileDot f g u v (0,0,k,b) (if b then p.2 else p.1)) =
      (![actualAtomWeightDot true f g,actualAtomWeightDot false u v,
        actualAtomWeightDot true u v,actualAtomWeightDot false f g] k) p := by
  fin_cases k <;>
    simp [fullScalarProfileDot,actualAtomWeightDot,map_mul,mul_comm]

/-- The product of the original actual weights equals the finite
scalar product exactly, without assuming an operator estimate. -/
theorem generalStreetInnerWeight_scalar_product_dot (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ)
    (i j : MaskIndex) (flip : Bool) (N : ℕ) :
    generalStreetInnerWeightDot r ψ χ i j flip N = fun p =>
      ∏ k : GeneralStreetInnerScalarIndexDot N,
        generalStreetInnerScalarProfileDot ψ χ i j flip k (generalStreetInnerScalarExtractDot k p) := by
  funext p
  symm
  unfold GeneralStreetInnerScalarIndexDot generalStreetInnerWeightDot
  simp_rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro k _
  rw [generalStreetBlockWeight_eq_native_dot]
  simp_rw [generalStreetInnerScalarProfileDot,generalStreetInnerScalarExtract_apply_dot,
    generalStreetNativeScalarProfile_pair_dot]
  simp [blockAmplitudeDot,Fin.prod_univ_four]

theorem generalStreetInnerScalarIndex_card_dot (N : ℕ) :
    Fintype.card (GeneralStreetInnerScalarIndexDot N)=8*N := by
  simp [GeneralStreetInnerScalarIndexDot,Nat.mul_comm]

section Bounds
variable {r : ℝ} {ψ χ : MaskIndex→ℝ→ℂ} {i j : MaskIndex}
  {R A : ℝ} (hψi : ScalarCancellationProfileDot R A (ψ i))
  (hχi : ScalarCancellationProfileDot R A (χ i))
  (hψj : ScalarCancellationProfileDot R A (ψ j))
  (hχj : ScalarCancellationProfileDot R A (χ j)) (flip : Bool) (N : ℕ)

include hψi hχi hψj hχj in
theorem generalStreetInnerWeight_contDiff_dot :
    ContDiff ℝ ∞ (generalStreetInnerWeightDot r ψ χ i j flip N) := by
  rw [generalStreetInnerWeight_scalar_product_dot]
  exact contDiff_prod (fun k _ => (generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k).smooth.comp
    (generalStreetInnerScalarExtractDot k).contDiff)

include hψi hχi hψj hχj in
theorem generalStreetInnerWeight_support_dot (hR : 0≤R) :
    tsupport (generalStreetInnerWeightDot r ψ χ i j flip N) ⊆
      closedBall (0:GeneralStreetInnerParamDot N) R := by
  apply closure_minimal _ isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right]
  apply generalStreetInnerScalarExtract_all_norm_dot p R hR
  intro k
  rw [Real.norm_eq_abs]
  by_contra! he
  apply hp
  rw [generalStreetInnerWeight_scalar_product_dot]
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    ((generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k).vanish _ he.le)

include hψi hχi hψj hχj in
theorem generalStreetInnerWeight_pointwise_bound_dot (_hA : 1≤A) (p : GeneralStreetInnerParamDot N) :
    ‖generalStreetInnerWeightDot r ψ χ i j flip N p‖≤A^(8*N) := by
  rw [generalStreetInnerWeight_scalar_product_dot]
  calc
    _ = ∏ k : GeneralStreetInnerScalarIndexDot N,
          ‖generalStreetInnerScalarProfileDot ψ χ i j flip k (generalStreetInnerScalarExtractDot k p)‖ :=
      norm_prod _ _
    _ ≤ ∏ k : GeneralStreetInnerScalarIndexDot N,A :=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
        (fun k _=>(generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k).norm_bound _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, generalStreetInnerScalarIndex_card_dot]

include hψi hχi hψj hχj in
theorem generalStreetInnerWeight_directional_bound_dot (hA : 1≤A)
    (p v : GeneralStreetInnerParamDot N) (hv : ‖v‖≤1) :
    ‖fderiv ℝ (generalStreetInnerWeightDot r ψ χ i j flip N) p v‖ ≤
      ((8*N:ℕ):ℝ)*A^(8*N+1) := by
  classical
  let a := fun (k : GeneralStreetInnerScalarIndexDot N) (p : GeneralStreetInnerParamDot N) =>
    generalStreetInnerScalarProfileDot ψ χ i j flip k (generalStreetInnerScalarExtractDot k p)
  have ha (k : GeneralStreetInnerScalarIndexDot N) : ContDiff ℝ ∞ (a k) :=
    (generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k).smooth.comp
      (generalStreetInnerScalarExtractDot k).contDiff
  have hD (k : GeneralStreetInnerScalarIndexDot N) : ‖fderiv ℝ (a k) p v‖≤A := by
    let f := generalStreetInnerScalarProfileDot ψ χ i j flip k
    let E := generalStreetInnerScalarExtractDot k
    have hf := generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k
    have hline : HasDerivAt (fun t:ℝ=>p+t•v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have hline' : HasDerivAt (fun t:ℝ=>E (p+t•v)) (E v) 0 :=
      E.hasFDerivAt.comp_hasDerivAt 0 hline
    have hf' : HasDerivAt f (deriv f (E p)) (E p) :=
      (hf.smooth.differentiable (by simp) _).hasDerivAt
    have hc := hf'.scomp_of_eq 0 hline' (by simp)
    have hCLM := ((ha k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have he : fderiv ℝ (a k) p v=(E v) • deriv f (E p) := hCLM.deriv.symm.trans hc.deriv
    rw [he,norm_smul]
    exact (mul_le_mul ((generalStreetInnerScalarExtract_norm_dot k v).trans hv)
      (hf.deriv_bound _) (norm_nonneg _) zero_le_one).trans (by simp)
  have hP : ∀ k : GeneralStreetInnerScalarIndexDot N,‖a k p‖≤A :=
    fun k=>(generalStreetInnerScalarProfile_good_dot hψi hχi hψj hχj flip k).norm_bound _
  rw [generalStreetInnerWeight_scalar_product_dot]
  change ‖fderiv ℝ (fun p=>∏ k : GeneralStreetInnerScalarIndexDot N,a k p) p v‖≤_
  rw [fderiv_finsetProd (fun k _=>(ha k).differentiable (by simp) p)]
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k : GeneralStreetInnerScalarIndexDot N,A^(8*N)*A := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,norm_prod]
      apply mul_le_mul _ (hD k) (norm_nonneg _) (pow_nonneg (by linarith) _)
      calc
        _ ≤ ∏ l∈(Finset.univ:Finset (GeneralStreetInnerScalarIndexDot N)).erase k,A :=
          Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun l _=>hP l)
        _ ≤ A^(8*N) := by
          rw [Finset.prod_const]
          apply pow_le_pow_right₀ hA
          exact (Finset.card_erase_le).trans_eq (by rw [Finset.card_univ, generalStreetInnerScalarIndex_card_dot])
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,generalStreetInnerScalarIndex_card_dot,
      nsmul_eq_mul,←pow_succ]

end Bounds

/-- Common single bound for the literal amplitude and every
unit-direction derivative, including N=0. -/
def generalStreetInnerAmplitudeBudgetDot (A : ℝ) (N : ℕ) : ℝ :=
  1+A^(8*N)+((8*N:ℕ):ℝ)*A^(8*N+1)

theorem generalStreetInnerAmplitudeBudget_ge_one_dot {A : ℝ} (hA : 1≤A) (N : ℕ) :
    1≤generalStreetInnerAmplitudeBudgetDot A N := by
  unfold generalStreetInnerAmplitudeBudgetDot
  have ha : 0≤A := by linarith
  have h₁ : 0≤A^(8*N) := pow_nonneg ha _
  have h₂ : 0≤((8*N:ℕ):ℝ)*A^(8*N+1) := by positivity
  linarith

#print axioms generalStreetInnerScalarExtract_apply_dot
#print axioms generalStreetInnerScalarExtract_norm_dot
#print axioms generalStreetInnerScalarExtract_all_norm_dot
#print axioms generalStreetInnerScalarProfile_good_dot
#print axioms generalStreetInnerWeight_scalar_product_dot
#print axioms generalStreetInnerScalarIndex_card_dot
#print axioms generalStreetInnerWeight_contDiff_dot
#print axioms generalStreetInnerWeight_support_dot
#print axioms generalStreetInnerWeight_pointwise_bound_dot
#print axioms generalStreetInnerWeight_directional_bound_dot
#print axioms generalStreetInnerAmplitudeBudget_ge_one_dot
end Wigner.SupplementPV
