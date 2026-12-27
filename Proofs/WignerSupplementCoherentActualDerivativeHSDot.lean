module
public import WignerSupplementCoherentJointC2Dot
public import WignerSupplementCoherentBandMatrixDot
public import OffEnergyBands

@[expose] public section
/-! Pointwise supplement (5.4) for actual Band-supported physical
vectors. Compact parametric torus coefficient extraction commutes
with the four scalar derivatives, preserving exact normalized
matrix entries and Gaussian finite HS. The only external interface
is the author's genuine local Eq (5.1) coherent pairing; no
unbounded operator derivative or assumed band filter is substituted. -/
open Complex MeasureTheory Matrix Filter Finset
open scoped Matrix.Norms.Elementwise Matrix BigOperators Topology ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

theorem partial_const_mul_unconditional_dot (c:ℂ) (f:XYDot→ℂ) (p v:XYDot) :
    coherentPartialDot v (fun x=>c*f x) p=c*coherentPartialDot v f p := by
  by_cases hc:c=0
  · subst c; simp [coherentPartialDot]
  by_cases hf:DifferentiableAt ℝ f p
  · rw [partial_mul_dot (differentiableAt_const c) hf]
    simp [coherentPartialDot]
  · have hn:¬DifferentiableAt ℝ (fun x=>c*f x) p:=by
      intro h
      have hh:=h.const_mul c⁻¹
      apply hf
      convert hh using 1
      funext x
      rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]
    unfold coherentPartialDot
    rw [fderiv_zero_of_not_differentiableAt hn,fderiv_zero_of_not_differentiableAt hf]
    simp

theorem coherentDerivative_const_mul_dot (c:ℂ) (f:XYDot→ℂ) (p:XYDot) (α:Fin 4) :
    coherentDerivativeDot α (fun x=>c*f x) p=c*coherentDerivativeDot α f p := by
  fin_cases α
  · rfl
  · exact partial_const_mul_unconditional_dot c f p axisXDot
  · exact partial_const_mul_unconditional_dot c f p axisYDot
  · change coherentPartialDot axisYDot (coherentPartialDot axisXDot (fun x=>c*f x)) p=_
    rw [show coherentPartialDot axisXDot (fun x=>c*f x) =
      fun x=>c*coherentPartialDot axisXDot f x by
        funext x; exact partial_const_mul_unconditional_dot c f x axisXDot]
    exact partial_const_mul_unconditional_dot c (coherentPartialDot axisXDot f) p axisYDot

theorem coherentDerivative_congr_open_dot {u:Set XYDot} (hu:IsOpen u)
    {p:XYDot} (hp:p∈u) {f g:XYDot→ℂ} (h:Set.EqOn f g u) (α:Fin 4) :
    coherentDerivativeDot α f p=coherentDerivativeDot α g p := by
  have he : f=ᶠ[𝓝 p]g:= (Filter.eventually_of_mem (hu.mem_nhds hp) h)
  fin_cases α
  · exact h hp
  · exact congrArg (fun D:XYDot→L[ℝ]ℂ=>D axisXDot) he.fderiv_eq
  · exact congrArg (fun D:XYDot→L[ℝ]ℂ=>D axisYDot) he.fderiv_eq
  · have hE : coherentPartialDot axisXDot f =ᶠ[𝓝 p] coherentPartialDot axisXDot g := by
      filter_upwards [hu.mem_nhds hp] with x hx
      exact congrArg (fun D:XYDot→L[ℝ]ℂ=>D axisXDot)
        (show f =ᶠ[𝓝 x] g from Filter.eventually_of_mem (hu.mem_nhds hx) h).fderiv_eq
    exact congrArg (fun D:XYDot→L[ℝ]ℂ=>D axisYDot) hE.fderiv_eq

def physicalEntryDerivativeDot {d:ℕ} (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d)
    (p:XYDot) (α:Fin 4) (k:CoherentModePairDot d) : ℂ :=
  coherentDerivativeDot α (fun x=>coherentPhysicalEntryDot (U x) k) p

/-- Generic actual torus family-to-derivative-HS join. The equality of
the torus family with the weighted physical kernel on the local open
set is an exact pairing identity, not assumed coefficient decay. -/
theorem finiteDerivativeHS_from_torus_dot {d:ℕ} {u:Set XYDot} (hu:IsOpen u)
    {p:XYDot} (hp:p∈u) (C q:ℝ) (hC:0≤C) (hq:q<1)
    (α:Fin 4)
    (F:((Fin d→ℝ)×(Fin d→ℝ))→XYDot→CoherentTorusPairDot d→ℂ)
    (hF:∀ r,SmoothTorusFamilyDot (F r) u)
    (weightedEntry:XYDot→CoherentModePairDot d→ℂ)
    (hCoe:∀ r x, x∈u→∀ k,
      (∫t,F r x t*conj (coherentPairPhaseDot k t) ∂coherentTorusPairMeasureDot d)=
      (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.1 i)) k.1*
        conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.2 i)) k.2))*weightedEntry x k)
    (hBound:∀ r, (∀ i,0≤r.1 i)→(∀ i,0≤r.2 i)→∀ t,
      ‖coherentDerivativeDot α (fun x=>F r x t) p‖≤C*Real.exp (q*coherentRadiiTotalDot r/2))
    (S:Finset (CoherentModePairDot d)) :
    ∑ k∈S,‖coherentDerivativeDot α (fun x=>weightedEntry x k) p‖^2 ≤
      C^2*(1/(1-q))^(2*d) := by
  apply finiteWeightedHS_from_radialBessel_dot hq C _ S
  intro r hr hr'
  let K:=coherentTorusDerivativeCM_Dot (hF r) hp α
  have hcoeff (k:CoherentModePairDot d) :
      coherentTorusCoeffDot K k =
        (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.1 i)) k.1*
          conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.2 i)) k.2))*
          coherentDerivativeDot α (fun x=>weightedEntry x k) p := by
    rw [coherentTorusDerivativeCoeff_dot]
    rw [coherentDerivative_congr_open_dot hu hp (fun x hx=>hCoe r x hx k) α]
    exact coherentDerivative_const_mul_dot _ _ p α
  have hsq (k:CoherentModePairDot d) :
      ‖coherentTorusCoeffDot K k‖^2 =
        ‖coherentDerivativeDot α (fun x=>weightedEntry x k) p‖^2*coherentPairMonomialDot k r := by
    rw [hcoeff,norm_mul,norm_mul,norm_conj,mul_pow,mul_pow,
      coherentRadiusCoeff_normSq_dot r.1 (fun i=>(hr i).le),
      coherentRadiusCoeff_normSq_dot r.2 (fun i=>(hr' i).le)]
    unfold coherentPairMonomialDot
    ring
  have h := coherentTorusCoeff_Bessel_dot K S (show 0≤C*Real.exp (q*coherentRadiiTotalDot r/2) by positivity)
    (hBound r (fun i=>(hr i).le) (fun i=>(hr' i).le))
  simp_rw [hsq] at h
  have he : (C*Real.exp (q*coherentRadiiTotalDot r/2))^2=C^2*Real.exp (q*coherentRadiiTotalDot r) := by
    rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
  rwa [he] at h

theorem physicalEntryDerivative_output_weight_dot {d:ℕ} (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d)
    (a:ℝ) (p:XYDot) (α:Fin 4) (k:CoherentModePairDot d) :
    coherentDerivativeDot α (fun x=>coherentOutputWeightedEntryDot a (U x) k) p =
      outputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k := by
  unfold coherentOutputWeightedEntryDot outputWeightMatrixDot physicalEntryDerivativeDot
  exact coherentDerivative_const_mul_dot _ _ _ _

theorem physicalEntryDerivative_input_weight_dot {d:ℕ} (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d)
    (a:ℝ) (p:XYDot) (α:Fin 4) (k:CoherentModePairDot d) :
    coherentDerivativeDot α (fun x=>coherentInputWeightedEntryDot a (U x) k) p =
      inputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k := by
  unfold coherentInputWeightedEntryDot inputWeightMatrixDot physicalEntryDerivativeDot
  exact coherentDerivative_const_mul_dot _ _ _ _

def actualNormalizedKernelDot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (p:XYDot) (z w:Fin d→ℂ) : ℂ :=
  normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q p) z w

/-- Exact scalar pairing interface for the author's local realization
of Eq (5.1), and only that interface. -/
def ActualCoherentPairingOnDot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d) (u:Set XYDot) : Prop :=
  ∀ p∈u,∀ z w:Fin d→ℂ,coherentOperatorKernelDot (U p) z w=actualNormalizedKernelDot P Q p z w

def outputActualWeightedTorusDot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (a:ℝ) (r:(Fin d→ℝ)×(Fin d→ℝ)) (p:XYDot) (t:CoherentTorusPairDot d) : ℂ :=
  (Real.exp (-a*d):ℂ)*actualNormalizedKernelDot P Q p
    (weightedCoherentRightDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1))
    (weightedCoherentLeftDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2))

def inputActualWeightedTorusDot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (a:ℝ) (r:(Fin d→ℝ)×(Fin d→ℝ)) (p:XYDot) (t:CoherentTorusPairDot d) : ℂ :=
  (Real.exp (-a*d):ℂ)*actualNormalizedKernelDot P Q p
    (weightedCoherentLeftDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1))
    (weightedCoherentRightDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2))

/-- Actual C² family on both weighted angular variables. -/
theorem actualWeightedTorus_smooth_dot {d:ℕ} (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (a:ℝ) {u:Set XYDot} (hu:IsOpen u)
    (hJ:ContDiffOn ℝ 2 (Function.uncurry
      (fun p (z:PacketPairDot d)=>actualNormalizedKernelDot P Q p z.1 z.2)) (u×ˢ Set.univ))
    (r:(Fin d→ℝ)×(Fin d→ℝ)) :
    SmoothTorusFamilyDot (outputActualWeightedTorusDot P Q a r) u ∧
      SmoothTorusFamilyDot (inputActualWeightedTorusDot P Q a r) u := by
  let K:=fun p (z:PacketPairDot d)=>(Real.exp (-a*d):ℂ)*actualNormalizedKernelDot P Q p z.1 z.2
  have hK:ContDiffOn ℝ 2 (Function.uncurry K) (u×ˢ Set.univ):=contDiffOn_const.mul hJ
  let g1:=fun t:CoherentTorusPairDot d=>
    (weightedCoherentRightDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1),
     weightedCoherentLeftDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2))
  let g2:=fun t:CoherentTorusPairDot d=>
    (weightedCoherentLeftDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1),
     weightedCoherentRightDot a (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2))
  have hg1:Continuous g1:=by
    unfold g1 weightedCoherentRightDot weightedCoherentLeftDot
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact continuous_const.mul ((continuous_apply i).comp ((coherentRadiusParam_cont_dot (fun i => Real.sqrt (r.1 i))).comp continuous_fst))
    · exact continuous_const.mul ((continuous_apply i).comp ((coherentRadiusParam_cont_dot (fun i => Real.sqrt (r.2 i))).comp continuous_snd))
  have hg2:Continuous g2:=by
    unfold g2 weightedCoherentRightDot weightedCoherentLeftDot
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact continuous_const.mul ((continuous_apply i).comp ((coherentRadiusParam_cont_dot (fun i => Real.sqrt (r.1 i))).comp continuous_fst))
    · exact continuous_const.mul ((continuous_apply i).comp ((coherentRadiusParam_cont_dot (fun i => Real.sqrt (r.2 i))).comp continuous_snd))
  exact ⟨smoothTorus_of_joint_dot hu K hK g1 hg1,smoothTorus_of_joint_dot hu K hK g2 hg2⟩

theorem actualOutputWeightedTorus_coeff_on_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (a:ℝ)
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d) {u:Set XYDot}
    (hpair:ActualCoherentPairingOnDot P Q U u)
    (r:(Fin d→ℝ)×(Fin d→ℝ)) (x:XYDot) (hx:x∈u) (k:CoherentModePairDot d) :
    (∫t,outputActualWeightedTorusDot P Q a r x t*conj (coherentPairPhaseDot k t)
      ∂coherentTorusPairMeasureDot d)=
      (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.1 i)) k.1*
        conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.2 i)) k.2))*
        coherentOutputWeightedEntryDot a (U x) k := by
  have he : (fun t=>outputActualWeightedTorusDot P Q a r x t)=
      fun t=>outputWeightedTorusKernelDot a (U x) r t := by
    funext t
    unfold outputActualWeightedTorusDot outputWeightedTorusKernelDot
    rw [←hpair x hx,weightedRight_radius_dot,weightedLeft_radius_dot]
    rfl
  simp_rw [he]
  exact outputWeightedTorusKernel_coeff_dot a (U x) r k

theorem actualInputWeightedTorus_coeff_on_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (a:ℝ)
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d) {u:Set XYDot}
    (hpair:ActualCoherentPairingOnDot P Q U u)
    (r:(Fin d→ℝ)×(Fin d→ℝ)) (x:XYDot) (hx:x∈u) (k:CoherentModePairDot d) :
    (∫t,inputActualWeightedTorusDot P Q a r x t*conj (coherentPairPhaseDot k t)
      ∂coherentTorusPairMeasureDot d)=
      (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.1 i)) k.1*
        conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (r.2 i)) k.2))*
        coherentInputWeightedEntryDot a (U x) k := by
  have he : (fun t=>inputActualWeightedTorusDot P Q a r x t)=
      fun t=>inputWeightedTorusKernelDot a (U x) r t := by
    funext t
    unfold inputActualWeightedTorusDot inputWeightedTorusKernelDot
    rw [←hpair x hx,weightedLeft_radius_dot,weightedRight_radius_dot]
    rfl
  simp_rw [he]
  exact inputWeightedTorusKernel_coeff_dot a (U x) r k

/-- Actual weighted derivative HS, with unchanged physical pairing
and both orientations. -/
theorem actualNormalized_derivative_HS_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (hP:P.IsHermitian) (hQ:Q.IsHermitian)
    {a t:ℝ} (ha:0<a) (ht:0<t) :
    ∃ r q C:ℝ,0<r ∧ r≤t ∧ 0<q ∧ q<1 ∧ 0≤C ∧
      ContDiffOn ℝ 2 (Function.uncurry (fun p (z:PacketPairDot d)=>
        actualNormalizedKernelDot P Q p z.1 z.2)) (Metric.ball (0:XYDot) r×ˢ Set.univ) ∧
      ∀ U:XYDot→PhysicalH d→L[ℂ]PhysicalH d,
      ActualCoherentPairingOnDot P Q U (Metric.ball 0 r) →
      ∀ p∈Metric.ball (0:XYDot) r,∀ α:Fin 4,∀ S:Finset (CoherentModePairDot d),
      (∑ k∈S,‖outputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k‖^2 ≤
        C^2*(1/(1-q))^(2*d)) ∧
      (∑ k∈S,‖inputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k‖^2 ≤
        C^2*(1/(1-q))^(2*d)) := by
  obtain ⟨r0,q,C,hr0,hq0,hq1,hC,hD⟩:=normalizedCayley_four_derivative_envelope_dot P Q hP hQ ha
  obtain ⟨rc,_,hrc,_,hc⟩:=normalizedCayleyVacuum_xy_local_bounds_dot P Q hP hQ
  obtain ⟨rr,_,hrr,_,hR⟩:=localC2_normed_bounds_dot
    (fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)) 0
    (coherentResolventXY_contDiffAt_zero_dot P Q)
  let r:=min (min r0 t) (min rc rr)
  let u:=Metric.ball (0:XYDot) r
  have hu:IsOpen u:=Metric.isOpen_ball
  have hC2:ContDiffOn ℝ 2
      (fun p:XYDot=>normalizedCayleyVacuumDot (Matrix.J (Fin d) ℝ) (coherentPhaseXYDot P Q p)) u :=
    fun p hp=>(hc p ((Metric.mem_ball.mp hp).trans_le
      ((min_le_right (min r0 t) _).trans (min_le_left _ _)))).1.contDiffWithinAt
  have hR2:ContDiffOn ℝ 2 (fun p:XYDot=>gaussianResolventDot (coherentPhaseXYDot P Q p)) u :=
    fun p hp=>(hR p ((Metric.mem_ball.mp hp).trans_le
      ((min_le_right (min r0 t) _).trans (min_le_right _ _)))).1.contDiffWithinAt
  have hJ:=normalizedCayley_joint_contDiffOn_dot P Q hP hQ u hC2 hR2
  refine ⟨r,q,C,by dsimp [r]; positivity,(min_le_left _ _).trans (min_le_right _ _),hq0,hq1,hC,hJ,?_⟩
  intro U hpair p hp α S
  have hh p' (hp':p'∈u) := hD p' ((Metric.mem_ball.mp hp').trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hmass:Real.exp (-a*d)≤1:=Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  constructor
  · simp_rw [←physicalEntryDerivative_output_weight_dot]
    apply finiteDerivativeHS_from_torus_dot hu hp C q hC hq1 α
      (outputActualWeightedTorusDot P Q a)
      (fun r=>(actualWeightedTorus_smooth_dot P Q a hu hJ r).1)
      (fun x=>coherentOutputWeightedEntryDot a (U x))
      (fun r x hx k=>actualOutputWeightedTorus_coeff_on_dot P Q a U hpair r x hx k) _ S
    intro r hr hr' t
    simp only [outputActualWeightedTorusDot]
    rw [coherentDerivative_const_mul_dot,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    have h := (hh p hp (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1)
      (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2) α).1
    rw [coherentRadius_sqSum_dot r.1 hr,coherentRadius_sqSum_dot r.2 hr'] at h
    exact (mul_le_mul_of_nonneg_right hmass (norm_nonneg _)).trans (by simpa [coherentRadiiTotalDot,actualNormalizedKernelDot] using h)
  · simp_rw [←physicalEntryDerivative_input_weight_dot]
    apply finiteDerivativeHS_from_torus_dot hu hp C q hC hq1 α
      (inputActualWeightedTorusDot P Q a)
      (fun r=>(actualWeightedTorus_smooth_dot P Q a hu hJ r).2)
      (fun x=>coherentInputWeightedEntryDot a (U x))
      (fun r x hx k=>actualInputWeightedTorus_coeff_on_dot P Q a U hpair r x hx k) _ S
    intro r hr hr' t
    simp only [inputActualWeightedTorusDot]
    rw [coherentDerivative_const_mul_dot,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    have h := (hh p hp (coherentRadiusParamDot (fun i=>Real.sqrt (r.1 i)) t.1)
      (coherentRadiusParamDot (fun i=>Real.sqrt (r.2 i)) t.2) α).2
    rw [coherentRadius_sqSum_dot r.1 hr,coherentRadius_sqSum_dot r.2 hr'] at h
    exact (mul_le_mul_of_nonneg_right hmass (norm_nonneg _)).trans (by simpa [coherentRadiiTotalDot,actualNormalizedKernelDot] using h)

#print axioms coherentDerivative_const_mul_dot
#print axioms coherentDerivative_congr_open_dot
#print axioms finiteDerivativeHS_from_torus_dot
#print axioms actualNormalized_derivative_HS_dot

end Wigner.SupplementPV
