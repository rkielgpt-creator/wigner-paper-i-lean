module
public import WignerSupplementGeneralRectangularRegularizationDot
public import WignerSteinStreetActualMovingTranslationDot
public import WignerSteinStreetActualFullWordMovingUniformDot
public import WignerSteinStreetAmbientCoefficientSmoothDot

@[expose] public section

/-! Genuine moving translated-test estimate for arbitrary intrinsic
rank and rectangular word parameters. The map Q(t,p) is the actual
translated word in a chart, not a formal distribution. The two
differential identities use the same tangent reconstruction V(t,p).
The actual common-word Gram determinant is regularized everywhere,
even at rank failures; its bad-set mass is a separate geometric input.
The final quantitative bound only assumes literal scalar directional
bounds and path velocity, not a translated-test or operator bound. -/

noncomputable section
namespace WignerPaperISteinStreet
open Matrix MeasureTheory Set
open scoped Matrix ContDiff BigOperators

section ScalarRegularization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def generalRegThetaWeightDot (ε : ℝ) (D : E → ℝ) (a : E → ℂ) (p : E) : ℂ :=
  (safeThetaDot ε (D p):ℂ)*a p

def generalRegBadWeightDot (ε : ℝ) (D : E → ℝ) (a : E → ℂ) (p : E) : ℝ :=
  ‖a p‖*(1-safeThetaDot ε (D p))

def generalRegBadSetDot (ε : ℝ) (D : E → ℝ) : Set E :=
  {p | |D p| ≤ Real.sqrt ε}

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem generalRegThetaWeight_contDiff_dot {ε : ℝ} (hε : 0 < ε)
    {D : E → ℝ} {a : E → ℂ} (hD : ContDiff ℝ 1 D) (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (generalRegThetaWeightDot ε D a) :=
  (Complex.ofRealCLM.contDiff.comp ((safeTheta_contDiff_dot hε 1).comp hD)).mul ha

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem generalRegBadSet_measurable_dot {ε : ℝ} {D : E → ℝ} (hD : Continuous D) :
    MeasurableSet (generalRegBadSetDot ε D) :=
  (isClosed_le hD.abs continuous_const).measurableSet

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem generalRegBadWeight_integrable_dot {ε : ℝ} (hε : 0 < ε)
    {D : E → ℝ} {a : E → ℂ} (hD : Continuous D) (ha : Continuous a)
    (hsa : HasCompactSupport a) :
    Integrable (generalRegBadWeightDot ε D a) volume := by
  have hT : Continuous (fun p : E => safeThetaDot ε (D p)) :=
    (safeTheta_contDiff_dot hε 1).continuous.comp hD
  exact (ha.norm.mul (continuous_const.sub hT)).integrable_of_hasCompactSupport
    hsa.norm.mul_right

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On the genuine bad determinant set pay all amplitude mass; off it
the regularizer's residual is at most ε. -/
theorem generalRegBadWeight_bound_dot {ε : ℝ} (hε : 0 < ε)
    {D : E → ℝ} {a : E → ℂ} (hD : Continuous D) (ha : Continuous a)
    (hsa : HasCompactSupport a) :
    (∫ p,generalRegBadWeightDot ε D a p) ≤
      (∫ p in generalRegBadSetDot ε D,‖a p‖)+ε*(∫ p,‖a p‖) := by
  have hI : Integrable (fun p => ‖a p‖) volume :=
    ha.norm.integrable_of_hasCompactSupport hsa.norm
  have hS := generalRegBadSet_measurable_dot (ε:=ε) hD
  have hJ := hI.indicator hS
  rw [← integral_indicator hS, ← integral_const_mul, ← integral_add hJ (hI.const_mul ε)]
  apply integral_mono (generalRegBadWeight_integrable_dot hε hD ha hsa)
    (hJ.add (hI.const_mul ε))
  intro p
  rw [Pi.add_apply]
  by_cases hp : p ∈ generalRegBadSetDot ε D
  · rw [Set.indicator_of_mem hp]
    have ht : 1-safeThetaDot ε (D p) ≤ 1 := by
      linarith [(safeTheta_bounds_dot hε (D p)).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _)))
  · rw [Set.indicator_of_notMem hp,zero_add]
    have hd : Real.sqrt ε ≤ |D p| := le_of_lt (lt_of_not_ge hp)
    calc
      _ ≤ ‖a p‖*ε := mul_le_mul_of_nonneg_left
        (safeTheta_residual_small_dot hε hd) (norm_nonneg _)
      _ = _ := mul_comm _ _

omit [FiniteDimensional ℝ E] in
theorem generalRegGoodReplacement_bound_dot {ε : ℝ} (hε : 0 < ε)
    {D : E → ℝ} {a g : E → ℂ} (hD : ContDiff ℝ 1 D)
    (ha : ContDiff ℝ 1 a) (hsa : HasCompactSupport a) (hg : Continuous g)
    {M : ℝ} (_hM : 0 ≤ M) (hgB : ∀ p,‖g p‖≤M) :
    ‖(∫ p,a p*g p)-(∫ p,generalRegThetaWeightDot ε D a p*g p)‖ ≤
      M*(∫ p,generalRegBadWeightDot ε D a p) := by
  have hsaG : HasCompactSupport (generalRegThetaWeightDot ε D a) := hsa.mul_left
  have hG : Continuous (generalRegThetaWeightDot ε D a) :=
    (generalRegThetaWeight_contDiff_dot hε hD ha).continuous
  have hI : Integrable (fun p => a p*g p) volume :=
    (ha.continuous.mul hg).integrable_of_hasCompactSupport hsa.mul_right
  have hJ : Integrable (fun p => generalRegThetaWeightDot ε D a p*g p) volume :=
    (hG.mul hg).integrable_of_hasCompactSupport hsaG.mul_right
  rw [← integral_sub hI hJ]
  calc
    _ ≤ ∫ p,‖a p*g p-generalRegThetaWeightDot ε D a p*g p‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ p,M*generalRegBadWeightDot ε D a p := by
      apply integral_mono (hI.sub hJ).norm
        ((generalRegBadWeight_integrable_dot hε hD.continuous ha.continuous hsa).const_mul M)
      intro p
      have ht : 0 ≤ 1-safeThetaDot ε (D p) :=
        sub_nonneg.mpr (safeTheta_bounds_dot hε (D p)).2
      have he : a p*g p-generalRegThetaWeightDot ε D a p*g p =
          ((1-safeThetaDot ε (D p):ℝ):ℂ)*(a p*g p) := by
        push_cast
        unfold generalRegThetaWeightDot
        ring
      simp only [Pi.sub_apply]
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,norm_mul]
      unfold generalRegBadWeightDot
      calc
        _ ≤ (1-safeThetaDot ε (D p))*(‖a p‖*M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgB p) (norm_nonneg _)) ht
        _ = _ := by ring
    _ = _ := integral_const_mul M _

end ScalarRegularization

section ActualDifferential
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {n k : ℕ}

/-- The two exact differential identities of the actual chart suffice
for the regularized derivative identity. They are needed only on the
true amplitude support; outside it every weighted column is zero.
No identity of derivatives of a formal word is substituted. -/
theorem generalRectangularMoving_identity_dot
    (Q : ℝ → E → Z) (V : ℝ → E → (Fin n → ℝ) →L[ℝ] Z)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : ℝ → Fin n → ℝ) (v : Fin k → E)
    (a : E → ℂ) (f : Z → ℂ) {ε : ℝ} (hε : 0 < ε)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hf : ContDiff ℝ 1 f)
    (t : ℝ)
    (hPath : ∀ p, p ∈ tsupport a → HasDerivAt (fun s => Q s p) (V t p (u t)) t)
    (hColumns : ∀ p, p ∈ tsupport a → ∀ j,
      fderiv ℝ (Q t) p (v j) = V t p (W p *ᵥ Pi.single j 1))
    (p : E) :
    generalRegThetaWeightDot ε (generalRectangularDetDot W) a p *
        deriv (fun s => f (Q s p)) t =
      ∑ j : Fin k, generalRectangularRegColumnWeightDot ε W (u t) a j p *
        fderiv ℝ (fun x => f (Q t x)) p (v j) := by
  by_cases hp : p ∈ tsupport a
  · let D := (fderiv ℝ f (Q t p)).comp (V t p)
    have hFD : HasFDerivAt f (fderiv ℝ f (Q t p)) (Q t p) :=
      (hf.differentiable (by norm_num) _).hasFDerivAt
    have ht : deriv (fun s => f (Q s p)) t = D (u t) :=
      (hFD.comp_hasDerivAt t (hPath p hp)).deriv
    have hQp : ContDiff ℝ 1 (Q t) :=
      hQ.comp (contDiff_const.prodMk contDiff_id)
    have hder := hFD.comp p (hQp.differentiable (by norm_num) p).hasFDerivAt
    have hcol (j : Fin k) :
        fderiv ℝ (fun x => f (Q t x)) p (v j) =
          D (W p *ᵥ Pi.single j 1) := by
      have he := congrArg (fun L : E →L[ℝ] ℂ => L (v j)) hder.fderiv
      simpa only [ContinuousLinearMap.comp_apply, hColumns p hp j, D] using! he
    have hvec := congrArg D (generalRectangularReg_column_sum_dot hε (W p) (u t))
    have hC :
        (∑ j : Fin k,(generalRectangularRegVecDot ε (W p) (u t) j:ℂ)*
          D (W p *ᵥ Pi.single j 1)) =
        (safeThetaDot ε ((W p)*(W p)ᴴ).det:ℂ)*D (u t) := by
      simpa only [map_sum,map_smul,Complex.real_smul] using hvec
    rw [ht]
    simp_rw [hcol, generalRectangularRegColumn_apply_dot]
    unfold generalRegThetaWeightDot generalRectangularDetDot
    calc
      _ = a p*((safeThetaDot ε ((W p)*(W p)ᴴ).det:ℂ)*D (u t)) := by ring
      _ = a p*(∑ j : Fin k,(generalRectangularRegVecDot ε (W p) (u t) j:ℂ)*
          D (W p *ᵥ Pi.single j 1)) := by rw [hC]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  · have ha0 : a p=0 := image_eq_zero_of_notMem_tsupport hp
    simp [generalRegThetaWeightDot,generalRectangularRegColumnWeightDot,generalRegScalarWeightDot,ha0]

end ActualDifferential

section Moving
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {n k : ℕ}

/-- Local-time version of the native generic compact moving IBP.
The exact derivative identity is only needed on the interval being
integrated, as the original proof already uses it there. This avoids
any assumption about an actual group chart at distant times. -/
theorem generalCompactParameterMoving_onIcc_dot {m:ℕ}
    (a:E→ℂ) (b:ℝ→Fin m→E→ℂ) (v:Fin m→E) (F:ℝ→E→ℂ)
    (ha:ContDiff ℝ 1 a) (hsa:HasCompactSupport a)
    (hb:∀ t j,ContDiff ℝ 1 (b t j)) (hsb:∀ t j,HasCompactSupport (b t j))
    (hF:ContDiff ℝ 1 (Function.uncurry F))
    {M t K:ℝ} (hM:0≤M) (ht:0≤t)
    (he:∀ s∈Set.Icc 0 t,∀ p,a p*deriv (fun y=>F y p) s=∑ j,b s j p*fderiv ℝ (F s) p (v j))
    (hbound:∀ s p,‖F s p‖≤M)
    (hcost:∀ s∈Set.Icc 0 t,∑ j,∫ p,‖fderiv ℝ (b s j) p (v j)‖≤K) :
    ‖(∫ p,a p*F t p)-(∫ p,a p*F 0 p)‖≤t*(M*K) := by
  let I:=fun s=>∫ p,a p*F s p
  let D:=fun s=>∫ p,a p*deriv (fun y=>F y p) s
  have hD(s:ℝ):HasDerivAt I (D s) s:=
    compact_weighted_parameter_derivative_dot a F ha hsa hF s
  have hC(s:ℝ):ContDiff ℝ 1 (F s):=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hbnd(s:ℝ)(hs:s∈Set.Icc 0 t):‖D s‖≤M*K:=by
    unfold D
    simp_rw [he s hs]
    rw [integral_finsetSum]
    · apply (norm_sum_le _ _).trans
      calc
        _ ≤ M*∑ j,∫ p,‖fderiv ℝ (b s j) p (v j)‖:=by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _=>compactC1_parameter_ibp_bound_dot
            (b s j) (F s) (v j) (hb s j) (hsb s j) (hC s) hM (hbound s)
        _ ≤ M*K:=mul_le_mul_of_nonneg_left (hcost s hs) hM
    · intro j _
      exact (compactC1_parameter_ibp_dot (b s j) (F s) (v j)
        (hb s j) (hsb s j) (hC s)).1
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=I) (f':=D) (a:=0) (b:=t)
    (fun s _=>(hD s).hasDerivWithinAt) (fun s hs=>hbnd s ⟨hs.1,hs.2.le⟩) t
    (Set.mem_Icc.mpr ⟨ht,le_rfl⟩)
  simpa [I,mul_comm] using hh

/-- Actual smooth translated test with explicit regularized integrated
derivative cost. The generic time-varying compact IBP theorem is
already native; we instantiate it with the literal rectangular Gram
regularization derived above. -/
theorem generalRectangularMovingTV_bound_dot
    (Q : ℝ → E → Z) (V : ℝ → E → (Fin n → ℝ) →L[ℝ] Z)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : ℝ → Fin n → ℝ) (v : Fin k → E)
    (a : E → ℂ) (f : Z → ℂ) {ε M t K : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j))
    (ha : ContDiff ℝ 1 a) (hsa : HasCompactSupport a) (hf : ContDiff ℝ 1 f)
    (hfB : ∀ z, ‖f z‖ ≤ M)
    (hPath : ∀ s ∈ Icc (0:ℝ) t, ∀ p, p ∈ tsupport a →
      HasDerivAt (fun y => Q y p) (V s p (u s)) s)
    (hColumns : ∀ s ∈ Icc (0:ℝ) t, ∀ p, p ∈ tsupport a → ∀ j,
      fderiv ℝ (Q s) p (v j) = V s p (W p *ᵥ Pi.single j 1))
    (hCost : ∀ s ∈ Icc 0 t, ∑ j : Fin k,
      ∫ p, ‖fderiv ℝ (generalRectangularRegColumnWeightDot ε W (u s) a j) p (v j)‖ ≤ K) :
    ‖(∫ p,a p*f (Q t p))-(∫ p,a p*f (Q 0 p))‖ ≤
      t*(M*K)+2*M*((∫ p in generalRegBadSetDot ε (generalRectangularDetDot W),‖a p‖)+
        ε*(∫ p,‖a p‖)) := by
  let D := generalRectangularDetDot W
  let F := fun s p => f (Q s p)
  let I := fun s => ∫ p,a p*F s p
  let J := fun s => ∫ p,generalRegThetaWeightDot ε D a p*F s p
  let R := ∫ p,generalRegBadWeightDot ε D a p
  have hD : ContDiff ℝ 1 D := generalRectangularDet_contDiff_dot hW
  have hF : ContDiff ℝ 1 (Function.uncurry F) := hf.comp hQ
  have hFB (s : ℝ) (p : E) : ‖F s p‖ ≤ M := hfB _
  have hJ : ‖J t-J 0‖ ≤ t*(M*K) :=
    generalCompactParameterMoving_onIcc_dot (generalRegThetaWeightDot ε D a)
      (fun s => generalRectangularRegColumnWeightDot ε W (u s) a) v F
      (generalRegThetaWeight_contDiff_dot hε hD ha) hsa.mul_left
      (fun s j => generalRectangularRegColumn_contDiff_dot hε hW (u s) j ha)
      (fun s j => hsa.mul_right) hF hM ht
      (fun s hs p => generalRectangularMoving_identity_dot Q V W u v a f hε hQ hf s
        (hPath s hs) (hColumns s hs) p) hFB hCost
  have hR (s : ℝ) : ‖I s-J s‖ ≤ M*R :=
    generalRegGoodReplacement_bound_dot hε hD ha hsa
      (hF.comp (contDiff_const.prodMk contDiff_id)).continuous hM (hFB s)
  have hd := generalRegBadWeight_bound_dot hε hD.continuous ha.continuous hsa
  change ‖I t-I 0‖ ≤ _
  rw [show I t-I 0=(I t-J t)+(J t-J 0)+(J 0-I 0) by abel]
  calc
    _ ≤ (‖I t-J t‖+‖J t-J 0‖)+‖J 0-I 0‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ M*R+t*(M*K)+M*R :=
      add_le_add (add_le_add (hR t) hJ) (by rw [norm_sub_rev]; exact hR 0)
    _ = t*(M*K)+2*M*R := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*M)) _

/-- Quantitative intrinsic TV bound, at arbitrary finite-type order N.
The literal bad-set condition is supplied at λ^(2N), while the
regularizing ε=λ^(4N) and moving velocity O(λ^(8N+1)) give O(λ).
No integrated derivative-cost or scalar operator estimate is assumed:
the cost is derived from actual pointwise derivatives and compact support. -/
theorem generalRectangularMovingTV_uniform_dot
    (Q : ℝ → E → Z) (V : ℝ → E → (Fin n → ℝ) →L[ℝ] Z)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : ℝ → Fin n → ℝ) (v : Fin k → E)
    (a : E → ℂ) (f : Z → ℂ) (S : Set E) (hS : IsCompact S)
    (N : ℕ) (hN : 0 < N) {«λ» A K U M Cbad : ℝ}
    (hScale : 0 < «λ») (hScale1 : «λ» ≤ 1) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (_hU : 0 ≤ U) (hM : 0 ≤ M) (hCbad : 0 ≤ Cbad)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j))
    (ha : ContDiff ℝ 1 a) (hsa : tsupport a ⊆ S) (hf : ContDiff ℝ 1 f)
    (hfB : ∀ z, ‖f z‖ ≤ M)
    (hPath : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, p ∈ tsupport a →
      HasDerivAt (fun y => Q y p) (V s p (u s)) s)
    (hColumns : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, p ∈ tsupport a → ∀ j,
      fderiv ℝ (Q s) p (v j) = V s p (W p *ᵥ Pi.single j 1))
    (ha0 : ∀ p ∈ S, ‖a p‖ ≤ A)
    (ha1 : ∀ p ∈ S, ∀ j, ‖fderiv ℝ a p (v j)‖ ≤ A)
    (hD1 : ∀ p ∈ S, ∀ j, |fderiv ℝ (generalRectangularDetDot W) p (v j)| ≤ K)
    (hN0 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ S, ∀ j,
      |generalRectangularAdjActionDot (W p) (u s) j| ≤ K*‖u s‖)
    (hN1 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ S, ∀ j,
      |fderiv ℝ (fun p => generalRectangularAdjActionDot (W p) (u s) j) p (v j)| ≤ K*‖u s‖)
    (hSpeed : ∀ s ∈ Icc (0:ℝ) 1, ‖u s‖ ≤ U*«λ»^(8*N+1))
    (hBad : (volume (S ∩ {p | |generalRectangularDetDot W p| ≤ «λ»^(2*N)})).toReal ≤ Cbad*«λ») :
    ‖(∫ p,a p*f (Q 1 p))-(∫ p,a p*f (Q 0 p))‖ ≤
      (3*(k:ℝ)*A*K^2*U*(volume S).toReal+2*A*(Cbad+(volume S).toReal))*M*«λ» := by
  have _ := hCbad
  let D := generalRectangularDetDot W
  let ε := «λ»^(4*N)
  let vol := (volume S).toReal
  have hε : 0 < ε := pow_pos hScale _
  have hε1 : ε ≤ 1 := pow_le_one₀ hScale.le hScale1
  have hεle : ε ≤ «λ» := pow_le_of_le_one hScale.le hScale1 (by omega : 4*N ≠ 0)
  have hE2 : ε^2 = «λ»^(8*N) := by
    unfold ε
    rw [← pow_mul]
    congr 1
    omega
  have hsqrt : Real.sqrt ε=«λ»^(2*N) := by
    unfold ε
    rw [show 4*N=2*N*2 by omega,pow_mul,Real.sqrt_sq_eq_abs,abs_of_nonneg (pow_nonneg hScale.le _)]
  have hD : ContDiff ℝ 1 D := generalRectangularDet_contDiff_dot hW
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have haS : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) hsa
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hBad' : (volume (S ∩ generalRegBadSetDot ε D)).toReal ≤ Cbad*«λ» := by
    simpa only [generalRegBadSetDot,hsqrt,D] using hBad
  have hBadA : (∫ p in generalRegBadSetDot ε D, ‖a p‖) ≤ A*(Cbad*«λ») :=
    (compact_amplitude_mass_subset_dot hS hSm (generalRegBadSet_measurable_dot hD.continuous)
      ha.continuous hsa hA0 ha0).trans (mul_le_mul_of_nonneg_left hBad' hA0)
  have hMass : (∫ p, ‖a p‖) ≤ A*vol :=
    compact_amplitude_mass_dot hS hSm ha.continuous hsa hA0 ha0
  have hCost (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ∑ j : Fin k, ∫ p, ‖fderiv ℝ (generalRectangularRegColumnWeightDot ε W (u s) a j) p (v j)‖ ≤
        3*(k:ℝ)*A*K^2*U*vol*«λ» := by
    have hc := generalRectangularRegColumn_integrated_dot hW ha (u s) v S hS
      hε hε1 hA hK (norm_nonneg (u s)) hsa ha0 ha1 hD1 (hN0 s hs) (hN1 s hs)
    apply hc.trans
    calc
      _ ≤ (3*(k:ℝ)*A*K^2*(U*«λ»^(8*N+1)))*vol/ε^2 := by
        gcongr
        exact hSpeed s hs
      _ = _ := by
        rw [hE2, pow_succ «λ» (8*N)]
        field_simp [hScale.ne']
  have hTV := generalRectangularMovingTV_bound_dot Q V W u v a f hε hM
    (show 0 ≤ (1:ℝ) by norm_num) hQ hW ha haS hf hfB hPath hColumns hCost
  have hE : 2*M*((∫ p in generalRegBadSetDot ε D, ‖a p‖)+ε*(∫ p, ‖a p‖)) ≤
      2*M*(A*(Cbad*«λ»)+«λ»*(A*vol)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hBadA (mul_le_mul hεle hMass (integral_nonneg (fun p => norm_nonneg _)) hScale.le)
  calc
    _ ≤ 1*(M*(3*(k:ℝ)*A*K^2*U*vol*«λ»))+
          2*M*((∫ p in generalRegBadSetDot ε D, ‖a p‖)+ε*(∫ p, ‖a p‖)) := hTV
    _ ≤ 1*(M*(3*(k:ℝ)*A*K^2*U*vol*«λ»))+2*M*(A*(Cbad*«λ»)+«λ»*(A*vol)) :=
      add_le_add_right hE _
    _ = _ := by dsimp [vol]; ring

end Moving

section ContinuousExtension
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Extend any derived smooth-test moving-word estimate to actual
bounded continuous tests, on the two compact translated support
images. No differentiability of Hilbert matrix coefficients is assumed;
the native generic bounded smooth approximation gives a factor three
only in its global sup bound. -/
theorem generalMovingTV_continuous_extension_dot
    (Q : ℝ → E → Z) (a : E → ℂ) (S : Set E) (hS : IsCompact S)
    (ha : Continuous a) (hsa : tsupport a ⊆ S)
    (hQ0 : Continuous (Q 0)) (hQ1 : Continuous (Q 1))
    (f : Z → ℂ) (hf : Continuous f) {M B : ℝ} (hM : 0 ≤ M)
    (hfB : ∀ z, ‖f z‖ ≤ M)
    (hSmooth : ∀ g : Z → ℂ, ContDiff ℝ 1 g → (∀ z,‖g z‖≤3*M) →
      ‖(∫ p,a p*g (Q 1 p))-(∫ p,a p*g (Q 0 p))‖ ≤ B) :
    ‖(∫ p,a p*f (Q 1 p))-(∫ p,a p*f (Q 0 p))‖ ≤ B := by
  let I := fun g : Z → ℂ => (∫ p,a p*g (Q 1 p))-(∫ p,a p*g (Q 0 p))
  let mass := ∫ p, ‖a p‖
  have hmass : 0 ≤ mass := integral_nonneg (fun _ => norm_nonneg _)
  have haS : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) hsa
  have hI : Integrable a volume := ha.integrable_of_hasCompactSupport haS
  let C := Q 0 '' S ∪ Q 1 '' S
  have hC : IsCompact C := (hS.image hQ0).union (hS.image hQ1)
  by_contra! hBad
  change B < ‖I f‖ at hBad
  let δ := (‖I f‖-B)/(4*(mass+1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hBad) (by positivity)
  obtain ⟨g,hg,hgB,hApprox⟩ :=
    boundedContinuous_smoothApprox_compact_dot hf hM hfB hC hδ
  have hGB : ‖I g‖ ≤ B := hSmooth g (hg.of_le (by simp)) hgB
  have hErr (t : ℝ) (hQt : Continuous (Q t)) (hsub : Q t '' S ⊆ C) :
      ‖(∫ p,a p*f (Q t p))-(∫ p,a p*g (Q t p))‖ ≤ δ*mass := by
    have hIf : Integrable (fun p => a p*f (Q t p)) volume :=
      (ha.mul (hf.comp hQt)).integrable_of_hasCompactSupport haS.mul_right
    have hIg : Integrable (fun p => a p*g (Q t p)) volume :=
      (ha.mul (hg.continuous.comp hQt)).integrable_of_hasCompactSupport haS.mul_right
    rw [← integral_sub hIf hIg]
    calc
      _ ≤ ∫ p, δ*‖a p‖ := by
        apply norm_integral_le_of_norm_le (hI.norm.const_mul δ)
        filter_upwards with p
        rw [← mul_sub,norm_mul,mul_comm δ]
        by_cases hp : p ∈ S
        · have hh := hApprox (Q t p) (hsub ⟨p,hp,rfl⟩)
          rw [norm_sub_rev] at hh
          exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        · have ha0 : a p=0 := image_eq_zero_of_notMem_tsupport (fun he => hp (hsa he))
          simp [ha0]
      _ = _ := integral_const_mul δ _
  have h0 := hErr 0 hQ0 (show Q 0 '' S ⊆ C from Set.subset_union_left)
  have h1 := hErr 1 hQ1 (show Q 1 '' S ⊆ C from Set.subset_union_right)
  have hDiff : ‖I f-I g‖ ≤ 2*δ*mass := by
    unfold I
    rw [show (∫ p,a p*f (Q 1 p))-(∫ p,a p*f (Q 0 p))-
        ((∫ p,a p*g (Q 1 p))-(∫ p,a p*g (Q 0 p))) =
        ((∫ p,a p*f (Q 1 p))-(∫ p,a p*g (Q 1 p)))-
        ((∫ p,a p*f (Q 0 p))-(∫ p,a p*g (Q 0 p))) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hδmass : 2*δ*mass ≤ (‖I f‖-B)/2 := by
    calc
      _ ≤ 2*δ*(mass+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by dsimp [δ]; field_simp [show mass+1 ≠ 0 by linarith]; ring
  have hTri : ‖I f‖ ≤ ‖I f-I g‖+‖I g‖ := by
    simpa only [sub_add_cancel] using norm_add_le (I f-I g) (I g)
  linarith

/-- The same intrinsic quantitative translation estimate for actual bounded
continuous tests. No new smooth-test bound is a premise: the previous
derived estimate is applied to the native smooth approximants. -/
theorem generalRectangularMovingTV_uniform_continuous_dot
    {n k : ℕ} (Q : ℝ → E → Z) (V : ℝ → E → (Fin n → ℝ) →L[ℝ] Z)
    (W : E → Matrix (Fin n) (Fin k) ℝ) (u : ℝ → Fin n → ℝ) (v : Fin k → E)
    (a : E → ℂ) (f : Z → ℂ) (S : Set E) (hS : IsCompact S)
    (N : ℕ) (hN : 0 < N) {«λ» A K U M Cbad : ℝ}
    (hScale : 0 < «λ») (hScale1 : «λ» ≤ 1) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hCbad : 0 ≤ Cbad)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) (hW : ∀ i j, ContDiff ℝ 1 (fun p => W p i j))
    (ha : ContDiff ℝ 1 a) (hsa : tsupport a ⊆ S) (hf : Continuous f)
    (hfB : ∀ z, ‖f z‖ ≤ M)
    (hPath : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, p ∈ tsupport a →
      HasDerivAt (fun y => Q y p) (V s p (u s)) s)
    (hColumns : ∀ s ∈ Icc (0:ℝ) 1, ∀ p, p ∈ tsupport a → ∀ j,
      fderiv ℝ (Q s) p (v j) = V s p (W p *ᵥ Pi.single j 1))
    (ha0 : ∀ p ∈ S, ‖a p‖ ≤ A)
    (ha1 : ∀ p ∈ S, ∀ j, ‖fderiv ℝ a p (v j)‖ ≤ A)
    (hD1 : ∀ p ∈ S, ∀ j, |fderiv ℝ (generalRectangularDetDot W) p (v j)| ≤ K)
    (hN0 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ S, ∀ j,
      |generalRectangularAdjActionDot (W p) (u s) j| ≤ K*‖u s‖)
    (hN1 : ∀ s ∈ Icc (0:ℝ) 1, ∀ p ∈ S, ∀ j,
      |fderiv ℝ (fun p => generalRectangularAdjActionDot (W p) (u s) j) p (v j)| ≤ K*‖u s‖)
    (hSpeed : ∀ s ∈ Icc (0:ℝ) 1, ‖u s‖ ≤ U*«λ»^(8*N+1))
    (hBad : (volume (S ∩ {p | |generalRectangularDetDot W p| ≤ «λ»^(2*N)})).toReal ≤ Cbad*«λ») :
    ‖(∫ p,a p*f (Q 1 p))-(∫ p,a p*f (Q 0 p))‖ ≤
      (3*(k:ℝ)*A*K^2*U*(volume S).toReal+2*A*(Cbad+(volume S).toReal))*(3*M)*«λ» := by
  have hQ0 : Continuous (Q 0) :=
    (hQ.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hQ1 : Continuous (Q 1) :=
    (hQ.comp (contDiff_const.prodMk contDiff_id)).continuous
  apply generalMovingTV_continuous_extension_dot Q a S hS ha.continuous hsa
    hQ0 hQ1 f hf hM hfB
  intro g hg hgB
  exact generalRectangularMovingTV_uniform_dot Q V W u v a g S hS N hN
    hScale hScale1 hA hK hU (by positivity : 0 ≤ 3*M) hCbad
    hQ hW ha hsa hg hgB hPath hColumns ha0 ha1 hD1 hN0 hN1 hSpeed hBad

end ContinuousExtension

#print axioms generalRegBadWeight_bound_dot
#print axioms generalRegGoodReplacement_bound_dot
#print axioms generalRectangularMoving_identity_dot
#print axioms generalCompactParameterMoving_onIcc_dot
#print axioms generalRectangularMovingTV_bound_dot
#print axioms generalRectangularMovingTV_uniform_dot
#print axioms generalMovingTV_continuous_extension_dot
#print axioms generalRectangularMovingTV_uniform_continuous_dot

end WignerPaperISteinStreet
