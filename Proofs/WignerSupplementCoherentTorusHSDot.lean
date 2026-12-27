module
public import WignerSupplementCoherentOriginDot
public import HermiteActual
public import WignerSupplementCoherentRadialHSDot
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Supplement (5.4): exact normalized Hermite monomial coefficient
extraction at arbitrary positive radii using the author's actual
coherent packet/Bargmann isometry and author-checked torus characters.
Finite Bessel is an actual Hilbert-space theorem; no formal
Bargmann-function realization or unproved Parseval identity is used. -/
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal Topology

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

abbrev CoherentTorusPairDot (d:ℕ) := (Fin d→TorusOne)×(Fin d→TorusOne)
def coherentTorusPairMeasureDot (d:ℕ) : Measure (CoherentTorusPairDot d) :=
  (torusProb d).prod (torusProb d)
instance coherentTorusPair_probability_dot (d:ℕ) :
    IsProbabilityMeasure (coherentTorusPairMeasureDot d) := by
  unfold coherentTorusPairMeasureDot torusProb; infer_instance

def coherentPairPhaseDot {d:ℕ} (k:CoherentModePairDot d)
    (p:CoherentTorusPairDot d) : ℂ :=
  phaseWeight k.1 p.1 * conj (phaseWeight k.2 p.2)

theorem coherentPairPhase_cont_dot {d:ℕ} (k:CoherentModePairDot d) :
    Continuous (coherentPairPhaseDot k) :=
  ((phaseWeight_cont k.1).comp continuous_fst).mul
    (Complex.continuous_conj.comp ((phaseWeight_cont k.2).comp continuous_snd))

def coherentPairPhaseCM_Dot {d:ℕ} (k:CoherentModePairDot d) :
    C(CoherentTorusPairDot d,ℂ) :=
  ⟨coherentPairPhaseDot k,coherentPairPhase_cont_dot k⟩

def coherentPairPhaseLp_Dot {d:ℕ} (k:CoherentModePairDot d) :
    Lp ℂ 2 (coherentTorusPairMeasureDot d) :=
  ContinuousMap.toLp 2 (coherentTorusPairMeasureDot d) ℂ (coherentPairPhaseCM_Dot k)

theorem coherentPairPhase_orthogonal_dot {d:ℕ} (k l:CoherentModePairDot d) :
    (∫ p, coherentPairPhaseDot l p*conj (coherentPairPhaseDot k p)
        ∂coherentTorusPairMeasureDot d) = if k=l then 1 else 0 := by
  classical
  have he : (fun p:CoherentTorusPairDot d=>coherentPairPhaseDot l p*conj (coherentPairPhaseDot k p)) =
      fun p=>(phaseWeight l.1 p.1*conj (phaseWeight k.1 p.1))*
        (phaseWeight k.2 p.2*conj (phaseWeight l.2 p.2)) := by
    funext p
    simp only [coherentPairPhaseDot,map_mul,Complex.conj_conj]
    ring
  rw [he,coherentTorusPairMeasureDot,
    integral_prod_mul (fun p=>phaseWeight l.1 p*conj (phaseWeight k.1 p))
      (fun p=>phaseWeight k.2 p*conj (phaseWeight l.2 p)),torus_orthogonal,torus_orthogonal]
  by_cases h1:k.1=l.1 <;> by_cases h2:k.2=l.2
  · have h : k=l := Prod.ext h1 h2
    simp [h]
  · have h : k≠l := fun H=>h2 (congrArg Prod.snd H)
    simp [h,h1,Ne.symm h2]
  · have h : k≠l := fun H=>h1 (congrArg Prod.fst H)
    simp [h,h1]
  · have h : k≠l := fun H=>h1 (congrArg Prod.fst H)
    simp [h,h1]

theorem coherentPairPhase_orthonormal_dot (d:ℕ) :
    Orthonormal ℂ (@coherentPairPhaseLp_Dot d) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [coherentPairPhaseLp_Dot,coherentPairPhaseLp_Dot,ContinuousMap.inner_toLp]
  exact coherentPairPhase_orthogonal_dot k l

def coherentTorusCoeffDot {d:ℕ} (K:C(CoherentTorusPairDot d,ℂ))
    (k:CoherentModePairDot d) : ℂ :=
  ∫ p,K p*conj (coherentPairPhaseDot k p) ∂coherentTorusPairMeasureDot d

theorem coherentTorusCoeff_inner_dot {d:ℕ} (K:C(CoherentTorusPairDot d,ℂ)) (k:CoherentModePairDot d) :
    coherentTorusCoeffDot K k =
      ⟪coherentPairPhaseLp_Dot k,ContinuousMap.toLp 2 (coherentTorusPairMeasureDot d) ℂ K⟫ := by
  rw [coherentPairPhaseLp_Dot,ContinuousMap.inner_toLp]
  rfl

/-- Exact torus Bessel at any fixed radii. Bound only the pointwise
supremum of the continuous kernel; normalized Haar mass is one. -/
theorem coherentTorusCoeff_Bessel_dot {d:ℕ} (K:C(CoherentTorusPairDot d,ℂ))
    (S:Finset (CoherentModePairDot d)) {B:ℝ} (hB:0≤B) (hK:∀ p,‖K p‖≤B) :
    ∑ k∈S,‖coherentTorusCoeffDot K k‖^2≤B^2 := by
  let f := ContinuousMap.toLp 2 (coherentTorusPairMeasureDot d) ℂ K
  have hnorm : ‖f‖≤B := by
    have hae := K.coeFn_toLp (p:=2) (𝕜:=ℂ) (coherentTorusPairMeasureDot d)
    have hbound : ∀ᵐ p ∂coherentTorusPairMeasureDot d,‖f p‖≤B := by
      filter_upwards [hae] with p hp
      change f p = K p at hp
      rw [hp]
      exact hK p
    simpa [MeasureTheory.measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hbound
  simp_rw [coherentTorusCoeff_inner_dot]
  exact ((coherentPairPhase_orthonormal_dot d).sum_inner_products_le (s:=S) f).trans
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

def coherentRadiusParamDot {d:ℕ} (r:Fin d→ℝ) (t:Fin d→TorusOne) : Fin d→ℂ :=
  fun i=>(r i:ℂ)*phaseParam t i

def coherentRadiusCoeffDot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) : ℂ :=
  ∏ i,((r i:ℂ)^(k i))/(Real.sqrt (Nat.factorial (k i):ℝ):ℂ)

theorem coherentRadiusParam_cont_dot {d:ℕ} (r:Fin d→ℝ) :
    Continuous (coherentRadiusParamDot r) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul ((continuous_apply i).comp (phaseParam_cont d))

theorem normalizedCoherent_cont_dot (d:ℕ) :
    Continuous (@normalizedCoherentDot d) := by
  unfold normalizedCoherentDot
  have hc : Continuous (@coherentParamDot d) := by unfold coherentParamDot; fun_prop
  exact (continuous_const (y:=(Real.sqrt (gramMass d):ℂ)⁻¹)).smul ((packetLp_continuous d).comp hc)

theorem radiusCoherentMonomial_dot {d:ℕ} (r:Fin d→ℝ) (t:Fin d→TorusOne) (k:Fin d→ℕ) :
    bargmann d (normalizedCoherentDot (coherentRadiusParamDot r t)) k =
      coherentRadiusCoeffDot r k * phaseWeight k t := by
  rw [normalizedCoherentMonomial_dot,coherentRadiusCoeffDot,phaseWeight,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [coherentRadiusParamDot,phaseParam,mul_pow,phaseMon_pow]
  ring

def coherentRadiusModeIntegrandDot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) (t:Fin d→TorusOne) :
    PhysicalH d :=
  conj (phaseWeight k t) • normalizedCoherentDot (coherentRadiusParamDot r t)

theorem coherentRadiusModeIntegrand_integrable_dot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) :
    Integrable (coherentRadiusModeIntegrandDot r k) (torusProb d) := by
  have h : Continuous (coherentRadiusModeIntegrandDot r k) :=
    (Complex.continuous_conj.comp (phaseWeight_cont k)).smul
      ((normalizedCoherent_cont_dot d).comp (coherentRadiusParam_cont_dot r))
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

def coherentRadiusModeDot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) : PhysicalH d :=
  ∫ t,coherentRadiusModeIntegrandDot r k t ∂torusProb d

/-- Arbitrary-radius physical Hermite extraction; not a postulated
Bargmann monomial expansion of the actual generating packet. -/
theorem coherentRadiusMode_exact_dot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) :
    coherentRadiusModeDot r k = coherentRadiusCoeffDot r k • physicalHermite k := by
  classical
  apply (bargmann d).injective
  ext m
  change coordB m (coherentRadiusModeDot r k)=_
  have h : coordB m (coherentRadiusModeDot r k) =
      coherentRadiusCoeffDot r m*(if k=m then 1 else 0) := by
    unfold coherentRadiusModeDot
    rw [←(coordB m).integral_comp_comm (coherentRadiusModeIntegrand_integrable_dot r k),
      ←torus_orthogonal m k,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [coherentRadiusModeIntegrandDot,map_smul,coordB_apply,radiusCoherentMonomial_dot,smul_eq_mul]
    ring
  rw [h,map_smul,bargmann_hermite]
  by_cases he:k=m
  · subst m; simp
  · simp [he,lp.single_apply_ne _ _ _ (Ne.symm he)]

theorem coherentRadiusCoeff_normSq_dot {d:ℕ} (u:Fin d→ℝ) (hu:∀ i,0≤u i) (k:Fin d→ℕ) :
    ‖coherentRadiusCoeffDot (fun i=>Real.sqrt (u i)) k‖^2 =
      coherentRadialMonomialDot k u := by
  unfold coherentRadiusCoeffDot coherentRadialMonomialDot
  rw [norm_prod,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),div_pow,
    ←pow_mul,show k i*2=2*k i by ring,pow_mul,
    Real.sq_sqrt (hu i),Real.sq_sqrt (by positivity : 0≤(Nat.factorial (k i):ℝ))]

def coherentEnergyDegreeDot {d:ℕ} (k:Fin d→ℕ) : ℕ := ∑ i,k i

theorem coherentRadiusCoeff_scale_dot {d:ℕ} (r:Fin d→ℝ) (k:Fin d→ℕ) (a:ℝ) :
    coherentRadiusCoeffDot (fun i=>a*r i) k =
      (a:ℂ)^(coherentEnergyDegreeDot k)*coherentRadiusCoeffDot r k := by
  unfold coherentRadiusCoeffDot coherentEnergyDegreeDot
  rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.ofReal_mul,mul_pow]
  ring

def coherentOperatorKernelDot {d:ℕ} (U:PhysicalH d→L[ℂ] PhysicalH d)
    (z w:Fin d→ℂ) : ℂ :=
  ⟪normalizedCoherentDot w,U (normalizedCoherentDot z)⟫

def coherentRadiusKernelCM_Dot {d:ℕ} (U:PhysicalH d→L[ℂ] PhysicalH d)
    (r s:Fin d→ℝ) : C(CoherentTorusPairDot d,ℂ) :=
  ⟨fun p=>coherentOperatorKernelDot U (coherentRadiusParamDot r p.1) (coherentRadiusParamDot s p.2),by
    unfold coherentOperatorKernelDot
    exact ((normalizedCoherent_cont_dot d).comp
      ((coherentRadiusParam_cont_dot s).comp continuous_snd)).inner
      (U.continuous.comp ((normalizedCoherent_cont_dot d).comp
        ((coherentRadiusParam_cont_dot r).comp continuous_fst)))⟩

def coherentPhysicalEntryDot {d:ℕ} (U:PhysicalH d→L[ℂ] PhysicalH d)
    (k:CoherentModePairDot d) : ℂ :=
  ⟪physicalHermite k.2,U (physicalHermite k.1)⟫

/-- Integrating a bounded operator's actual coherent kernel over the
two tori gives the actual matrix coefficient times the two normalized
radial monomials. The first packet is linear (input), the second
conjugate-linear (output). -/
theorem coherentRadiusKernel_coefficient_dot {d:ℕ} (U:PhysicalH d→L[ℂ] PhysicalH d)
    (r s:Fin d→ℝ) (k:CoherentModePairDot d) :
    coherentTorusCoeffDot (coherentRadiusKernelCM_Dot U r s) k =
      coherentRadiusCoeffDot r k.1*conj (coherentRadiusCoeffDot s k.2)*
        coherentPhysicalEntryDot U k := by
  unfold coherentTorusCoeffDot coherentTorusPairMeasureDot
  have he : (fun p:CoherentTorusPairDot d=>coherentRadiusKernelCM_Dot U r s p*
      conj (coherentPairPhaseDot k p))=
      fun p=>⟪coherentRadiusModeIntegrandDot s k.2 p.2,
        U (coherentRadiusModeIntegrandDot r k.1 p.1)⟫ := by
    funext p
    simp only [coherentRadiusKernelCM_Dot,ContinuousMap.coe_mk,coherentOperatorKernelDot,
      coherentRadiusModeIntegrandDot,coherentPairPhaseDot,map_mul,Complex.conj_conj,
      map_smul,inner_smul_left,inner_smul_right]
    ring
  rw [he]
  have hint : Integrable (fun p:CoherentTorusPairDot d =>
      ⟪coherentRadiusModeIntegrandDot s k.2 p.2,U (coherentRadiusModeIntegrandDot r k.1 p.1)⟫)
      ((torusProb d).prod (torusProb d)) := by
    rw [←he]
    exact ((coherentRadiusKernelCM_Dot U r s).continuous.mul
      (Complex.continuous_conj.comp (coherentPairPhase_cont_dot k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_prod _ hint]
  have hinner (t:Fin d→TorusOne) :
      (∫ v,⟪coherentRadiusModeIntegrandDot s k.2 v,U (coherentRadiusModeIntegrandDot r k.1 t)⟫
        ∂torusProb d)=⟪coherentRadiusModeDot s k.2,U (coherentRadiusModeIntegrandDot r k.1 t)⟫ := by
    let W := U (coherentRadiusModeIntegrandDot r k.1 t)
    have hc : (∫ v,⟪W,coherentRadiusModeIntegrandDot s k.2 v⟫ ∂torusProb d)=
        ⟪W,coherentRadiusModeDot s k.2⟫ :=
      (innerSL ℂ W).integral_comp_comm (coherentRadiusModeIntegrand_integrable_dot s k.2)
    have hh := congrArg conj hc
    simpa only [←integral_conj,inner_conj_symm] using hh
  simp_rw [hinner]
  have houter : (∫ t,⟪coherentRadiusModeDot s k.2,U (coherentRadiusModeIntegrandDot r k.1 t)⟫
      ∂torusProb d)=⟪coherentRadiusModeDot s k.2,U (coherentRadiusModeDot r k.1)⟫ :=
    ((innerSL ℂ (coherentRadiusModeDot s k.2)).comp U).integral_comp_comm
      (coherentRadiusModeIntegrand_integrable_dot r k.1)
  rw [houter,coherentRadiusMode_exact_dot,coherentRadiusMode_exact_dot,coherentPhysicalEntryDot,
    map_smul,inner_smul_left,inner_smul_right]
  ring


#print axioms CoherentTorusPairDot
#print axioms coherentTorusPairMeasureDot
#print axioms coherentTorusPair_probability_dot
#print axioms coherentPairPhaseDot
#print axioms coherentPairPhase_cont_dot
#print axioms coherentPairPhaseCM_Dot
#print axioms coherentPairPhaseLp_Dot
#print axioms coherentPairPhase_orthogonal_dot
#print axioms coherentPairPhase_orthonormal_dot
#print axioms coherentTorusCoeffDot
#print axioms coherentTorusCoeff_inner_dot
#print axioms coherentTorusCoeff_Bessel_dot
#print axioms coherentRadiusParamDot
#print axioms coherentRadiusCoeffDot
#print axioms coherentRadiusParam_cont_dot
#print axioms normalizedCoherent_cont_dot
#print axioms radiusCoherentMonomial_dot
#print axioms coherentRadiusModeIntegrandDot
#print axioms coherentRadiusModeIntegrand_integrable_dot
#print axioms coherentRadiusModeDot
#print axioms coherentRadiusMode_exact_dot
#print axioms coherentRadiusCoeff_normSq_dot
#print axioms coherentEnergyDegreeDot
#print axioms coherentRadiusCoeff_scale_dot
#print axioms coherentOperatorKernelDot
#print axioms coherentRadiusKernelCM_Dot
#print axioms coherentPhysicalEntryDot
#print axioms coherentRadiusKernel_coefficient_dot
end Wigner.SupplementPV
