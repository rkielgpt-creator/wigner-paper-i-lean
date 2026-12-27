module
public import WignerSteinStreetRegularizedAdjugateDot
public import WignerSteinStreetCompactParameterIBPDot

@[expose] public section

/-! Rectangular regularization of intrinsic word derivatives. The true
square Gram matrix is formed from the actual rectangular columns; no
selection of one nonvanishing minor on the whole parameter set is
required. The numbers n,k are arbitrary, including n=0 (generated rank
zero). The derivative estimates use the existing native scalar safe
reciprocal/adjugate and compact parameter integration machinery. -/

noncomputable section
namespace WignerPaperISteinStreet
open Matrix MeasureTheory Set
open scoped Matrix ContDiff BigOperators

section Algebra
variable {n k : ℕ}

def generalRectangularAdjActionDot (W : Matrix (Fin n) (Fin k) ℝ)
    (u : Fin n → ℝ) : Fin k → ℝ :=
  Wᴴ *ᵥ ((W*Wᴴ).adjugate *ᵥ u)

def generalRectangularRegVecDot (ε : ℝ) (W : Matrix (Fin n) (Fin k) ℝ)
    (u : Fin n → ℝ) : Fin k → ℝ :=
  Wᴴ *ᵥ safeAdjugateVecDot ε (W*Wᴴ) u

theorem generalRectangularRegVec_eq_dot (ε : ℝ) (W : Matrix (Fin n) (Fin k) ℝ)
    (u : Fin n → ℝ) :
    generalRectangularRegVecDot ε W u =
      safeRecipDot ε (W*Wᴴ).det • generalRectangularAdjActionDot W u := by
  unfold generalRectangularRegVecDot generalRectangularAdjActionDot safeAdjugateVecDot
  rw [Matrix.mulVec_smul]

/-- Exact identity for all actual rectangular word columns, even when
the Gram determinant is zero. There is no unregularized inverse. -/
theorem generalRectangularReg_identity_dot {ε : ℝ} (hε : 0 < ε)
    (W : Matrix (Fin n) (Fin k) ℝ) (u : Fin n → ℝ) :
    W *ᵥ generalRectangularRegVecDot ε W u =
      safeThetaDot ε (W*Wᴴ).det • u := by
  unfold generalRectangularRegVecDot
  rw [Matrix.mulVec_mulVec, safeAdjugate_identity_dot hε]

/-- The actual regularized sum of the columns, in a form suitable for
the continuous-linear-map chain rule. -/
theorem generalRectangularReg_column_sum_dot {ε : ℝ} (hε : 0 < ε)
    (W : Matrix (Fin n) (Fin k) ℝ) (u : Fin n → ℝ) :
    (∑ j : Fin k, (generalRectangularRegVecDot ε W u j) •
       (W *ᵥ Pi.single j 1)) = safeThetaDot ε (W*Wᴴ).det • u := by
  rw [← generalRectangularReg_identity_dot hε W u]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply, Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end Algebra

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n k : ℕ}

/-- Entrywise C¹ of the actual determinant, with no use of rank. -/
theorem generalSquareDet_contDiff_dot {W : E → Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) :
    ContDiff ℝ 1 (fun p => (W p).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum (fun σ _ =>
    contDiff_const.mul (contDiff_prod (fun i _ => hW (σ i) i)))

theorem generalSquareAdj_entry_contDiff_dot {W : E → Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) (i j : Fin n) :
    ContDiff ℝ 1 (fun p => (W p).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply generalSquareDet_contDiff_dot
  intro a b
  by_cases ha : a=j
  · subst a
    simpa [Matrix.updateRow_self] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : E => (Pi.single i 1 : Fin n → ℝ) b))
  · simpa [Matrix.updateRow_ne ha] using hW a b

theorem generalRectangularGram_entry_contDiff_dot
    {W : E → Matrix (Fin n) (Fin k) ℝ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) (i j : Fin n) :
    ContDiff ℝ 1 (fun p => (W p*(W p)ᴴ) i j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  exact ContDiff.sum (fun l _ => (hW i l).mul (hW j l))

/-- The literal Gram scalar used by the regularizer; definitionally
the same Gram determinant as the actual common-word rank receiver. -/
def generalRectangularDetDot (W : E → Matrix (Fin n) (Fin k) ℝ) (p : E) : ℝ :=
  (W p*(W p)ᴴ).det

theorem generalRectangularDet_contDiff_dot {W : E → Matrix (Fin n) (Fin k) ℝ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) :
    ContDiff ℝ 1 (generalRectangularDetDot W) :=
  generalSquareDet_contDiff_dot (generalRectangularGram_entry_contDiff_dot hW)

theorem generalRectangularAdjAction_entry_contDiff_dot
    {W : E → Matrix (Fin n) (Fin k) ℝ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) (u : Fin n → ℝ) (j : Fin k) :
    ContDiff ℝ 1 (fun p => generalRectangularAdjActionDot (W p) u j) := by
  simp only [generalRectangularAdjActionDot, Matrix.mulVec_apply_eq_sum,
    Matrix.conjTranspose_apply, star_trivial]
  exact ContDiff.sum (fun i _ => (hW i j).mul
    (ContDiff.sum (fun l _ =>
      (generalSquareAdj_entry_contDiff_dot
        (generalRectangularGram_entry_contDiff_dot hW) i l).mul contDiff_const)))

def generalRegScalarWeightDot (ε : ℝ) (D N : E → ℝ) (a : E → ℂ) (p : E) : ℂ :=
  a p * ((safeRecipDot ε (D p)*N p : ℝ) : ℂ)

def generalRectangularRegColumnWeightDot (ε : ℝ)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : Fin n → ℝ)
    (a : E → ℂ) (j : Fin k) : E → ℂ :=
  generalRegScalarWeightDot ε (generalRectangularDetDot W)
    (fun p => generalRectangularAdjActionDot (W p) u j) a

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem generalRectangularRegColumn_apply_dot (ε : ℝ)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : Fin n → ℝ)
    (a : E → ℂ) (j : Fin k) (p : E) :
    generalRectangularRegColumnWeightDot ε W u a j p =
      a p * (generalRectangularRegVecDot ε (W p) u j : ℂ) := by
  rw [generalRectangularRegVec_eq_dot]
  rfl

theorem generalRegScalarWeight_contDiff_dot {ε : ℝ} (hε : 0 < ε)
    {D N : E → ℝ} {a : E → ℂ}
    (hD : ContDiff ℝ 1 D) (hN : ContDiff ℝ 1 N) (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (generalRegScalarWeightDot ε D N a) :=
  ha.mul (Complex.ofRealCLM.contDiff.comp
    (((safeRecip_contDiff_dot hε 1).comp hD).mul hN))

theorem generalRectangularRegColumn_contDiff_dot {ε : ℝ} (hε : 0 < ε)
    {W : E → Matrix (Fin n) (Fin k) ℝ} {a : E → ℂ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j))
    (u : Fin n → ℝ) (j : Fin k) (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (generalRectangularRegColumnWeightDot ε W u a j) :=
  generalRegScalarWeight_contDiff_dot hε (generalRectangularDet_contDiff_dot hW)
    (generalRectangularAdjAction_entry_contDiff_dot hW u j) ha

/-- Directional derivative cost for an actual scalar numerator N and
denominator determinant D, using the native exact safe reciprocal
line derivative. The numerator and its directional derivative are
bounded proportionally to U (the moving normalized velocity). -/
theorem generalRegScalarWeight_direction_bound_dot {D N : E → ℝ} {a : E → ℂ}
    (hD : ContDiff ℝ 1 D) (hN : ContDiff ℝ 1 N) (ha : ContDiff ℝ 1 a)
    (p v : E) {ε A K U : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hU : 0 ≤ U)
    (ha0 : ‖a p‖ ≤ A) (ha1 : ‖fderiv ℝ a p v‖ ≤ A)
    (hD1 : |fderiv ℝ D p v| ≤ K) (hN0 : |N p| ≤ K*U)
    (hN1 : |fderiv ℝ N p v| ≤ K*U) :
    ‖fderiv ℝ (generalRegScalarWeightDot ε D N a) p v‖ ≤
      3*A*K^2*U/ε^2 := by
  let L := fun t : ℝ => p+t•v
  let d := fun t : ℝ => D (L t)
  let N' := fun t : ℝ => N (L t)
  let X := fun t : ℝ => safeRecipDot ε (d t)*N' t
  let Q := generalRegScalarWeightDot ε D N a
  have hL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hd : HasDerivAt d (fderiv ℝ D p v) 0 :=
    (hD.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hL (by simp [L])
  have hn : HasDerivAt N' (fderiv ℝ N p v) 0 :=
    (hN.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hL (by simp [L])
  have hN₀ : |N' 0| ≤ K*U := by simpa [N',L] using hN0
  have hInv : 1/ε ≤ 1/ε^2 :=
    (div_le_div_iff₀ hε (by positivity)).2 (by nlinarith)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK2 : K ≤ K^2 := by nlinarith
  have hX0 : |X 0| ≤ K^2*U/ε^2 := by
    unfold X
    rw [abs_mul]
    calc
      _ ≤ (1/ε)*(K*U) := mul_le_mul (safeRecip_abs_le_dot hε _) hN₀ (abs_nonneg _) (by positivity)
      _ ≤ (1/ε^2)*(K^2*U) := mul_le_mul hInv
        (mul_le_mul_of_nonneg_right hK2 hU) (by positivity) (by positivity)
      _ = _ := by ring
  have hXd := safeRecip_product_derivative_dot hε hd hn
  have hXd' : HasDerivAt X (deriv X 0) 0 := by
    rw [show deriv X 0 = _ from hXd.deriv]
    exact hXd
  have hX1 : |deriv X 0| ≤ 2*K^2*U/ε^2 := by
    calc
      _ ≤ (1/ε^2)*|fderiv ℝ D p v| *|N' 0|+(1/ε)*|fderiv ℝ N p v| :=
        safeRecip_product_derivative_bound_dot hε hd hn
      _ ≤ (1/ε^2)*K*(K*U)+(1/ε^2)*(K^2*U) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hD1 (by positivity))
            hN₀ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hInv
            (hN1.trans (mul_le_mul_of_nonneg_right hK2 hU)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hA0 : HasDerivAt (fun t => a (L t)) (fderiv ℝ a p v) 0 :=
    (ha.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hL (by simp [L])
  have hXc : HasDerivAt (fun t : ℝ => (X t : ℂ)) (Complex.ofReal (deriv X 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hXd'
  have hQ0 : HasDerivAt (fun t => Q (L t))
      (fderiv ℝ a p v*(X 0:ℂ)+a p*(Complex.ofReal (deriv X 0))) 0 := by
    simpa [Q,generalRegScalarWeightDot,X,d,N',L] using! hA0.mul hXc
  have hCQ : ContDiff ℝ 1 Q := generalRegScalarWeight_contDiff_dot hε hD hN ha
  have hQ1 := (hCQ.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hL (by simp [L])
  have he : fderiv ℝ Q p v =
      fderiv ℝ a p v*(X 0:ℂ)+a p*(Complex.ofReal (deriv X 0)) :=
    hQ1.deriv.symm.trans hQ0.deriv
  change ‖fderiv ℝ Q p v‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ a p v*(X 0:ℂ)‖+‖a p*(Complex.ofReal (deriv X 0))‖ := norm_add_le _ _
    _ ≤ A*(K^2*U/ε^2)+A*(2*K^2*U/ε^2) := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul ha1 hX0 (abs_nonneg _) (zero_le_one.trans hA))
        (mul_le_mul ha0 hX1 (abs_nonneg _) (zero_le_one.trans hA))
    _ = _ := by ring

end Smooth

section Integrated
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {n k : ℕ}

/-- True integral derivative cost for every column of the actual
rectangular word matrix. Directional regularity and bounds are
required only on a fixed compact set containing the amplitude support.
The derivative outside it is exactly zero. -/
theorem generalRectangularRegColumn_integrated_dot
    {W : E → Matrix (Fin n) (Fin k) ℝ} {a : E → ℂ}
    (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j)) (ha : ContDiff ℝ 1 a)
    (u : Fin n → ℝ) (v : Fin k → E) (S : Set E) (hS : IsCompact S)
    {ε A K U : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 1 ≤ A) (hK : 1 ≤ K) (hU : 0 ≤ U)
    (hsa : tsupport a ⊆ S)
    (ha0 : ∀ p ∈ S, ‖a p‖ ≤ A)
    (ha1 : ∀ p ∈ S, ∀ j, ‖fderiv ℝ a p (v j)‖ ≤ A)
    (hD1 : ∀ p ∈ S, ∀ j, |fderiv ℝ (generalRectangularDetDot W) p (v j)| ≤ K)
    (hN0 : ∀ p ∈ S, ∀ j, |generalRectangularAdjActionDot (W p) u j| ≤ K*U)
    (hN1 : ∀ p ∈ S, ∀ j,
      |fderiv ℝ (fun p => generalRectangularAdjActionDot (W p) u j) p (v j)| ≤ K*U) :
    ∑ j : Fin k, ∫ p, ‖fderiv ℝ (generalRectangularRegColumnWeightDot ε W u a j) p (v j)‖ ≤
      (3*(k:ℝ)*A*K^2*U)*(volume S).toReal/ε^2 := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have hBound (j : Fin k) :
      (∫ p,‖fderiv ℝ (generalRectangularRegColumnWeightDot ε W u a j) p (v j)‖) ≤
        (3*A*K^2*U/ε^2)*(volume S).toReal := by
    let b := generalRectangularRegColumnWeightDot ε W u a j
    let db := fun p => ‖fderiv ℝ b p (v j)‖
    have hsb : tsupport b ⊆ tsupport a := tsupport_mul_subset_left
    have hb : ContDiff ℝ 1 b := generalRectangularRegColumn_contDiff_dot hε hW u j ha
    have hbcs : HasCompactSupport b := hS.of_isClosed_subset (isClosed_tsupport _) (hsb.trans hsa)
    have hdcs : HasCompactSupport db := (hbcs.fderiv_apply ℝ (v j)).norm
    let : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
    have hdi : Integrable db (volume.restrict S) :=
      ((fderiv_direction_continuous_dot hb (v j)).norm.integrable_of_hasCompactSupport hdcs).restrict
    have hOutside (p : E) (hp : p ∉ S) : db p = 0 := by
      unfold db
      rw [fderiv_of_notMem_tsupport ℝ (fun he => hp (hsa (hsb he))),
        show (0 : E →L[ℝ] ℂ) (v j) = 0 from rfl,norm_zero]
    calc
      _ = ∫ p in S, db p := (setIntegral_eq_integral_of_forall_compl_eq_zero hOutside).symm
      _ ≤ ∫ p in S, 3*A*K^2*U/ε^2 := by
        apply integral_mono_ae hdi (integrable_const _)
        filter_upwards [ae_restrict_mem hSm] with p hp
        exact generalRegScalarWeight_direction_bound_dot (generalRectangularDet_contDiff_dot hW)
          (generalRectangularAdjAction_entry_contDiff_dot hW u j) ha p (v j)
          hε hε1 hA hK hU (ha0 p hp) (ha1 p hp j) (hD1 p hp j) (hN0 p hp j) (hN1 p hp j)
      _ = _ := by simp [integral_const,measureReal_def,smul_eq_mul,mul_comm]
  calc
    _ ≤ ∑ j : Fin k, (3*A*K^2*U/ε^2)*(volume S).toReal :=
      Finset.sum_le_sum fun j _ => hBound j
    _ = (k:ℝ)*((3*A*K^2*U/ε^2)*(volume S).toReal) := by simp [nsmul_eq_mul]
    _ = _ := by ring

end Integrated

#print axioms generalRectangularRegVec_eq_dot
#print axioms generalRectangularReg_identity_dot
#print axioms generalRectangularReg_column_sum_dot
#print axioms generalRectangularDet_contDiff_dot
#print axioms generalRectangularAdjAction_entry_contDiff_dot
#print axioms generalRegScalarWeight_direction_bound_dot
#print axioms generalRectangularRegColumn_integrated_dot
end WignerPaperISteinStreet
