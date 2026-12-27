module
public import WignerSupplementCoherentTorusHSDot
public import WignerSupplementCoherentWeightedMarginDot

@[expose] public section

/-! Supplement (5.4): actual finite Hilbert--Schmidt matrix-entry
bound through the two normalized generating-packet variables,
with the correct input/output orientation. The weighted coefficients
are actual physical Hermite matrix elements, not an unrelated
analytic coefficient sequence. -/
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

def coherentEnergyDot {d:ℕ} (k:Fin d→ℕ) : ℝ :=
  2*(coherentEnergyDegreeDot k:ℝ)+d

def coherentOutputWeightedEntryDot {d:ℕ} (a:ℝ)
    (U:PhysicalH d→L[ℂ] PhysicalH d) (k:CoherentModePairDot d) : ℂ :=
  (Real.exp (a*coherentEnergyDot k.2-2*a*coherentEnergyDot k.1):ℂ) *
    coherentPhysicalEntryDot U k

def coherentInputWeightedEntryDot {d:ℕ} (a:ℝ)
    (U:PhysicalH d→L[ℂ] PhysicalH d) (k:CoherentModePairDot d) : ℂ :=
  (Real.exp (a*coherentEnergyDot k.1-2*a*coherentEnergyDot k.2):ℂ) *
    coherentPhysicalEntryDot U k

theorem phaseParam_norm_one_dot {d:ℕ} (t:Fin d→TorusOne) (i:Fin d) :
    ‖phaseParam t i‖=1 := by
  simp [phaseParam,phaseMon,AddCircle.fourier_apply,Circle.norm_coe]

theorem coherentRadius_sqSum_dot {d:ℕ} (u:Fin d→ℝ) (hu:∀ i,0≤u i)
    (t:Fin d→TorusOne) :
    coherentSqSumDot (coherentRadiusParamDot (fun i=>Real.sqrt (u i)) t) =
      ∑ i,u i := by
  unfold coherentSqSumDot
  apply Finset.sum_congr rfl
  intro i _
  simp [coherentRadiusParamDot,Complex.norm_real,Real.norm_eq_abs,
    phaseParam_norm_one_dot,Real.sq_sqrt (hu i)]

theorem weightedRight_radius_dot {d:ℕ} (a:ℝ) (r:Fin d→ℝ) (t:Fin d→TorusOne) :
    weightedCoherentRightDot a (coherentRadiusParamDot r t) =
      coherentRadiusParamDot (fun i=>Real.exp (-4*a)*r i) t := by
  ext i
  simp [weightedCoherentRightDot,coherentRadiusParamDot,Complex.ofReal_mul,mul_assoc]

theorem weightedLeft_radius_dot {d:ℕ} (a:ℝ) (r:Fin d→ℝ) (t:Fin d→TorusOne) :
    weightedCoherentLeftDot a (coherentRadiusParamDot r t) =
      coherentRadiusParamDot (fun i=>Real.exp (2*a)*r i) t := by
  ext i
  simp [weightedCoherentLeftDot,coherentRadiusParamDot,Complex.ofReal_mul,mul_assoc]

def outputWeightedTorusKernelDot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ] PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) :
    C(CoherentTorusPairDot d,ℂ) :=
  (Real.exp (-a*d):ℂ) • coherentRadiusKernelCM_Dot U
    (fun i=>Real.exp (-4*a)*Real.sqrt (p.1 i))
    (fun i=>Real.exp (2*a)*Real.sqrt (p.2 i))

def inputWeightedTorusKernelDot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ] PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) :
    C(CoherentTorusPairDot d,ℂ) :=
  (Real.exp (-a*d):ℂ) • coherentRadiusKernelCM_Dot U
    (fun i=>Real.exp (2*a)*Real.sqrt (p.1 i))
    (fun i=>Real.exp (-4*a)*Real.sqrt (p.2 i))

theorem coherentTorusCoeff_smul_dot {d:ℕ} (c:ℂ) (K:C(CoherentTorusPairDot d,ℂ))
    (k:CoherentModePairDot d) :
    coherentTorusCoeffDot (c•K) k=c*coherentTorusCoeffDot K k := by
  unfold coherentTorusCoeffDot
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp [mul_assoc,smul_eq_mul]

theorem realExp_pow_cast_dot (x:ℝ) (n:ℕ) :
    (Real.exp x:ℂ)^n=(Real.exp ((n:ℝ)*x):ℂ) := by
  exact_mod_cast (Real.exp_natCast_mul n x).symm

theorem outputWeightedTorusKernel_coeff_dot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ]PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (k:CoherentModePairDot d) :
    coherentTorusCoeffDot (outputWeightedTorusKernelDot a U p) k =
      coherentRadiusCoeffDot (fun i=>Real.sqrt (p.1 i)) k.1*
        conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (p.2 i)) k.2)*
        coherentOutputWeightedEntryDot a U k := by
  rw [outputWeightedTorusKernelDot,coherentTorusCoeff_smul_dot,
    coherentRadiusKernel_coefficient_dot,coherentRadiusCoeff_scale_dot,
    coherentRadiusCoeff_scale_dot,map_mul,map_pow,Complex.conj_ofReal,
    realExp_pow_cast_dot,realExp_pow_cast_dot]
  unfold coherentOutputWeightedEntryDot coherentEnergyDot
  have h : (Real.exp (-a*d):ℂ)*(Real.exp ((coherentEnergyDegreeDot k.1:ℝ)*(-4*a)):ℂ)*
      (Real.exp ((coherentEnergyDegreeDot k.2:ℝ)*(2*a)):ℂ) =
        (Real.exp (a*(2*(coherentEnergyDegreeDot k.2:ℝ)+d)-
            2*a*(2*(coherentEnergyDegreeDot k.1:ℝ)+d)):ℂ) := by
    exact_mod_cast (show Real.exp (-a*d)*Real.exp ((coherentEnergyDegreeDot k.1:ℝ)*(-4*a))*
        Real.exp ((coherentEnergyDegreeDot k.2:ℝ)*(2*a)) = _ by
      rw [←Real.exp_add,←Real.exp_add]; congr 1; push_cast; ring)
  rw [←h]
  ring

theorem inputWeightedTorusKernel_coeff_dot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ]PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (k:CoherentModePairDot d) :
    coherentTorusCoeffDot (inputWeightedTorusKernelDot a U p) k =
      coherentRadiusCoeffDot (fun i=>Real.sqrt (p.1 i)) k.1*
        conj (coherentRadiusCoeffDot (fun i=>Real.sqrt (p.2 i)) k.2)*
        coherentInputWeightedEntryDot a U k := by
  rw [inputWeightedTorusKernelDot,coherentTorusCoeff_smul_dot,
    coherentRadiusKernel_coefficient_dot,coherentRadiusCoeff_scale_dot,
    coherentRadiusCoeff_scale_dot,map_mul,map_pow,Complex.conj_ofReal,
    realExp_pow_cast_dot,realExp_pow_cast_dot]
  unfold coherentInputWeightedEntryDot coherentEnergyDot
  have h : (Real.exp (-a*d):ℂ)*(Real.exp ((coherentEnergyDegreeDot k.1:ℝ)*(2*a)):ℂ)*
      (Real.exp ((coherentEnergyDegreeDot k.2:ℝ)*(-4*a)):ℂ) =
        (Real.exp (a*(2*(coherentEnergyDegreeDot k.1:ℝ)+d)-
            2*a*(2*(coherentEnergyDegreeDot k.2:ℝ)+d)):ℂ) := by
    exact_mod_cast (show Real.exp (-a*d)*Real.exp ((coherentEnergyDegreeDot k.1:ℝ)*(2*a))*
        Real.exp ((coherentEnergyDegreeDot k.2:ℝ)*(-4*a)) = _ by
      rw [←Real.exp_add,←Real.exp_add]; congr 1; push_cast; ring)
  rw [←h]
  ring

theorem outputWeightedTorusKernel_coeffSq_dot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ]PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (hp:∀ i,0≤p.1 i) (hp':∀ i,0≤p.2 i)
    (k:CoherentModePairDot d) :
    ‖coherentTorusCoeffDot (outputWeightedTorusKernelDot a U p) k‖^2 =
      ‖coherentOutputWeightedEntryDot a U k‖^2*coherentPairMonomialDot k p := by
  rw [outputWeightedTorusKernel_coeff_dot,norm_mul,norm_mul,norm_conj,mul_pow,mul_pow,
    coherentRadiusCoeff_normSq_dot p.1 hp,coherentRadiusCoeff_normSq_dot p.2 hp']
  unfold coherentPairMonomialDot
  ring

theorem inputWeightedTorusKernel_coeffSq_dot {d:ℕ} (a:ℝ) (U:PhysicalH d→L[ℂ]PhysicalH d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (hp:∀ i,0≤p.1 i) (hp':∀ i,0≤p.2 i)
    (k:CoherentModePairDot d) :
    ‖coherentTorusCoeffDot (inputWeightedTorusKernelDot a U p) k‖^2 =
      ‖coherentInputWeightedEntryDot a U k‖^2*coherentPairMonomialDot k p := by
  rw [inputWeightedTorusKernel_coeff_dot,norm_mul,norm_mul,norm_conj,mul_pow,mul_pow,
    coherentRadiusCoeff_normSq_dot p.1 hp,coherentRadiusCoeff_normSq_dot p.2 hp']
  unfold coherentPairMonomialDot
  ring

theorem outputWeightedTorusKernel_bound_dot {d:ℕ} (a C q:ℝ) (ha:0≤a) (_hC:0≤C)
    (U:PhysicalH d→L[ℂ]PhysicalH d)
    (hK:∀ z w:Fin d→ℂ,‖coherentOperatorKernelDot U
      (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2))
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (hp:∀ i,0≤p.1 i) (hp':∀ i,0≤p.2 i)
    (t:CoherentTorusPairDot d) :
    ‖outputWeightedTorusKernelDot a U p t‖≤C*Real.exp (q*coherentRadiiTotalDot p/2) := by
  let z := coherentRadiusParamDot (fun i=>Real.sqrt (p.1 i)) t.1
  let w := coherentRadiusParamDot (fun i=>Real.sqrt (p.2 i)) t.2
  have h := hK z w
  rw [coherentRadius_sqSum_dot p.1 hp,coherentRadius_sqSum_dot p.2 hp'] at h
  change ‖(Real.exp (-a*d):ℂ)*coherentOperatorKernelDot U
    (coherentRadiusParamDot (fun i=>Real.exp (-4*a)*Real.sqrt (p.1 i)) t.1)
    (coherentRadiusParamDot (fun i=>Real.exp (2*a)*Real.sqrt (p.2 i)) t.2)‖≤_
  rw [←weightedRight_radius_dot,←weightedLeft_radius_dot,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  have hmass : Real.exp (-a*d)≤1 := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  calc
    _ ≤ 1*‖coherentOperatorKernelDot U (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)‖ :=
      mul_le_mul_of_nonneg_right hmass (norm_nonneg _)
    _ ≤ _ := by simpa [coherentRadiiTotalDot] using h

theorem inputWeightedTorusKernel_bound_dot {d:ℕ} (a C q:ℝ) (ha:0≤a) (_hC:0≤C)
    (U:PhysicalH d→L[ℂ]PhysicalH d)
    (hK:∀ z w:Fin d→ℂ,‖coherentOperatorKernelDot U
      (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2))
    (p:(Fin d→ℝ)×(Fin d→ℝ)) (hp:∀ i,0≤p.1 i) (hp':∀ i,0≤p.2 i)
    (t:CoherentTorusPairDot d) :
    ‖inputWeightedTorusKernelDot a U p t‖≤C*Real.exp (q*coherentRadiiTotalDot p/2) := by
  let z := coherentRadiusParamDot (fun i=>Real.sqrt (p.1 i)) t.1
  let w := coherentRadiusParamDot (fun i=>Real.sqrt (p.2 i)) t.2
  have h := hK z w
  rw [coherentRadius_sqSum_dot p.1 hp,coherentRadius_sqSum_dot p.2 hp'] at h
  change ‖(Real.exp (-a*d):ℂ)*coherentOperatorKernelDot U
    (coherentRadiusParamDot (fun i=>Real.exp (2*a)*Real.sqrt (p.1 i)) t.1)
    (coherentRadiusParamDot (fun i=>Real.exp (-4*a)*Real.sqrt (p.2 i)) t.2)‖≤_
  rw [←weightedLeft_radius_dot,←weightedRight_radius_dot,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _)]
  have hmass : Real.exp (-a*d)≤1 := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  calc
    _ ≤ 1*‖coherentOperatorKernelDot U (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)‖ :=
      mul_le_mul_of_nonneg_right hmass (norm_nonneg _)
    _ ≤ _ := by simpa [coherentRadiiTotalDot] using h

/-- Actual finite HS estimate for output-energy-weighted entries,
given the already strict kernel pointwise Gaussian envelope. The
torus Bessel premise of the radial module is now discharged. -/
theorem outputWeightedHS_dot {d:ℕ} (a C q:ℝ) (ha:0≤a) (hC:0≤C) (hq:q<1)
    (U:PhysicalH d→L[ℂ]PhysicalH d)
    (hK:∀ z w:Fin d→ℂ,‖coherentOperatorKernelDot U
      (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2))
    (S:Finset (CoherentModePairDot d)) :
    ∑ k∈S,‖coherentOutputWeightedEntryDot a U k‖^2≤C^2*(1/(1-q))^(2*d) := by
  apply finiteWeightedHS_from_radialBessel_dot hq C _ S
  intro p hp hp'
  have h := coherentTorusCoeff_Bessel_dot (outputWeightedTorusKernelDot a U p) S
    (show 0≤C*Real.exp (q*coherentRadiiTotalDot p/2) by positivity)
    (outputWeightedTorusKernel_bound_dot a C q ha hC U hK p
      (fun i=>(hp i).le) (fun i=>(hp' i).le))
  simp_rw [outputWeightedTorusKernel_coeffSq_dot a U p (fun i=>(hp i).le) (fun i=>(hp' i).le)] at h
  have he : (C*Real.exp (q*coherentRadiiTotalDot p/2))^2=
      C^2*Real.exp (q*coherentRadiiTotalDot p) := by rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
  rwa [he] at h

theorem inputWeightedHS_dot {d:ℕ} (a C q:ℝ) (ha:0≤a) (hC:0≤C) (hq:q<1)
    (U:PhysicalH d→L[ℂ]PhysicalH d)
    (hK:∀ z w:Fin d→ℂ,‖coherentOperatorKernelDot U
      (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)‖ ≤
        C*Real.exp (q*(coherentSqSumDot z+coherentSqSumDot w)/2))
    (S:Finset (CoherentModePairDot d)) :
    ∑ k∈S,‖coherentInputWeightedEntryDot a U k‖^2≤C^2*(1/(1-q))^(2*d) := by
  apply finiteWeightedHS_from_radialBessel_dot hq C _ S
  intro p hp hp'
  have h := coherentTorusCoeff_Bessel_dot (inputWeightedTorusKernelDot a U p) S
    (show 0≤C*Real.exp (q*coherentRadiiTotalDot p/2) by positivity)
    (inputWeightedTorusKernel_bound_dot a C q ha hC U hK p
      (fun i=>(hp i).le) (fun i=>(hp' i).le))
  simp_rw [inputWeightedTorusKernel_coeffSq_dot a U p (fun i=>(hp i).le) (fun i=>(hp' i).le)] at h
  have he : (C*Real.exp (q*coherentRadiiTotalDot p/2))^2=
      C^2*Real.exp (q*coherentRadiiTotalDot p) := by rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
  rwa [he] at h


#print axioms coherentEnergyDot
#print axioms coherentOutputWeightedEntryDot
#print axioms coherentInputWeightedEntryDot
#print axioms phaseParam_norm_one_dot
#print axioms coherentRadius_sqSum_dot
#print axioms weightedRight_radius_dot
#print axioms weightedLeft_radius_dot
#print axioms outputWeightedTorusKernelDot
#print axioms inputWeightedTorusKernelDot
#print axioms coherentTorusCoeff_smul_dot
#print axioms realExp_pow_cast_dot
#print axioms outputWeightedTorusKernel_coeff_dot
#print axioms inputWeightedTorusKernel_coeff_dot
#print axioms outputWeightedTorusKernel_coeffSq_dot
#print axioms inputWeightedTorusKernel_coeffSq_dot
#print axioms outputWeightedTorusKernel_bound_dot
#print axioms inputWeightedTorusKernel_bound_dot
#print axioms outputWeightedHS_dot
#print axioms inputWeightedHS_dot
end Wigner.SupplementPV
