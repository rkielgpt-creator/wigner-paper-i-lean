module
public import WignerSupplementCoherentActualDerivativeHSDot
public import OffEnergyBands

@[expose] public section
/-! Paper I supplement (5.4): actual finite Hermite support and scalar
parameter derivatives of physical band pairings. No operator norm
differentiability or assumed exponential off-energy estimate. -/
open Complex Matrix MeasureTheory Filter Finset Set
open scoped BigOperators Topology ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace Wigner.SupplementPV
open Flandrin FixedCount.Oscillator

theorem physicalHermite_coeff_dot {d:ℕ} (k:Fin d→ℕ) (v:PhysicalH d) :
    ⟪physicalHermite k,v⟫=bargmann d v k := by
  rw [←(bargmann d).inner_map_map,bargmann_hermite,lp.inner_single_left]
  simp

theorem oscillatorWeight_eq_coherentEnergy_dot {d:ℕ} (k:Fin d→ℕ) :
    oscillatorWeightDot d k=coherentEnergyDot k := by
  simp [oscillatorWeightDot,coherentEnergyDot,coherentEnergyDegreeDot,
    Nat.cast_add,Nat.cast_mul]

def dyadicBandModesDot (d i:ℕ) : Finset (Fin d→ℕ) :=
  energyBandModesDot d (2^i)

theorem dyadicBandModes_mem_iff_dot {d i:ℕ} (k:Fin d→ℕ) :
    k∈dyadicBandModesDot d i ↔ inEnergyBandDot ((2:ℝ)^i) k := by
  simpa [dyadicBandModesDot,Nat.cast_pow] using energyBandModes_mem_iff_dot d (2^i) k

/-- Exact finite expansion for the author's existing physical Band. -/
theorem actualBand_support_expansion_dot {d i:ℕ} (v:PhysicalH d)
    (hv:Flandrin.Graph.Band ((2:ℝ)^i) v) :
    v=∑ k∈dyadicBandModesDot d i,(bargmann d v k) • physicalHermite k := by
  classical
  apply (bargmann d).injective
  let L:=lp.evalCLM ℂ (fun _:Fin d→ℕ=>ℂ) 2
  ext m
  change bargmann d v m=L m (bargmann d
    (∑ k∈dyadicBandModesDot d i,(bargmann d v k) • physicalHermite k))
  rw [map_sum,map_sum]
  simp only [map_smul,bargmann_hermite,smul_eq_mul]
  change bargmann d v m=∑ k∈dyadicBandModesDot d i,
    bargmann d v k * (lp.single 2 k (1:ℂ) : FockH d) m
  by_cases hm:m∈dyadicBandModesDot d i
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro j hj hne
      rw [lp.single_apply_ne _ _ _ hne.symm,mul_zero]
  · have hz : bargmann d v m=0 := by
      by_contra h
      apply hm
      rw [dyadicBandModes_mem_iff_dot]
      simpa only [inEnergyBandDot,←oscillatorWeight_eq_coherentEnergy_dot] using hv m h
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne:m≠j:=fun h=>hm (h.symm ▸ hj)
    rw [lp.single_apply_ne _ _ _ hne,mul_zero]

theorem actualBand_projection_dot {d i:ℕ} (v:PhysicalH d)
    (hv:Flandrin.Graph.Band ((2:ℝ)^i) v) :
    physicalBandProjectionDot (dyadicBandModesDot d i) v=v := by
  rw [physicalBandProjection_apply_dot]
  simp_rw [physicalHermite_coeff_dot]
  exact (actualBand_support_expansion_dot v hv).symm

theorem coherentRadiusCoeff_one_ne_zero_dot {d:ℕ} (k:Fin d→ℕ) :
    coherentRadiusCoeffDot (fun _:Fin d=>1) k≠0 := by
  unfold coherentRadiusCoeffDot
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hpos : 0<Real.sqrt (Nat.factorial (k j):ℝ):=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos (k j))
  exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- Actual Hermite entry C², via coefficient extraction at every
radius one. Weighted HS separately uses arbitrary radii. -/
theorem actualPhysicalEntry_contDiffOn_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ)
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d) {u:Set XYDot}
    (hu:IsOpen u) (hpair:ActualCoherentPairingOnDot P Q U u)
    (hJ:ContDiffOn ℝ 2 (Function.uncurry (fun p (z:PacketPairDot d)=>
      actualNormalizedKernelDot P Q p z.1 z.2)) (u×ˢ Set.univ))
    (k:CoherentModePairDot d) :
    ContDiffOn ℝ 2 (fun p=>coherentPhysicalEntryDot (U p) k) u := by
  let r:Fin d→ℝ:=fun _=>1
  let g:=fun t:CoherentTorusPairDot d=>
    ((coherentRadiusParamDot r t.1,coherentRadiusParamDot r t.2),
      conj (coherentPairPhaseDot k t))
  let K:=fun p (z:PacketPairDot d × ℂ)=>actualNormalizedKernelDot P Q p z.1.1 z.1.2*z.2
  have hg:Continuous g := by
    exact (((coherentRadiusParam_cont_dot r).comp continuous_fst).prodMk
      ((coherentRadiusParam_cont_dot r).comp continuous_snd)).prodMk
      (Complex.continuous_conj.comp (coherentPairPhase_cont_dot k))
  have hcomp:ContDiffOn ℝ 2
      (fun t:XYDot × (PacketPairDot d × ℂ)=>actualNormalizedKernelDot P Q t.1 t.2.1.1 t.2.1.2)
      (u×ˢ Set.univ) := by
    exact hJ.comp (f:=fun t:XYDot × (PacketPairDot d × ℂ)=>(t.1,t.2.1))
      (by fun_prop) (fun t ht=>⟨ht.1,Set.mem_univ _⟩)
  have hK : ContDiffOn ℝ 2 (Function.uncurry K) (u×ˢ Set.univ):=
    hcomp.mul (g:=fun t:XYDot × (PacketPairDot d × ℂ)=>t.2.2) (by fun_prop)
  have hI := compact_image_paramIntegral_C2_dot (coherentTorusPairMeasureDot d) g hg K hu hK
  let c:=coherentRadiusCoeffDot r k.1*conj (coherentRadiusCoeffDot r k.2)
  have hc:c≠0:=mul_ne_zero (coherentRadiusCoeff_one_ne_zero_dot k.1)
    (by simpa using coherentRadiusCoeff_one_ne_zero_dot k.2)
  have hE (p:XYDot) (hp:p∈u) :
      (∫t,K p (g t) ∂coherentTorusPairMeasureDot d)=c*coherentPhysicalEntryDot (U p) k := by
    have he : (fun t=>K p (g t))=(fun t=>coherentRadiusKernelCM_Dot (U p) r r t*
        conj (coherentPairPhaseDot k t)) := by
      funext t
      dsimp [K,g,coherentRadiusKernelCM_Dot]
      rw [hpair p hp]
    rw [he]
    exact coherentRadiusKernel_coefficient_dot (U p) r r k
  apply (contDiffOn_const.mul hI : ContDiffOn ℝ 2
    (fun p=>c⁻¹*(∫t,K p (g t) ∂coherentTorusPairMeasureDot d)) u).congr
  intro p hp
  rw [hE p hp,←mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem coherentDerivative_add_C2_dot {u:Set XYDot} (hu:IsOpen u)
    {p:XYDot} (hp:p∈u) {f g:XYDot→ℂ}
    (hf:ContDiffOn ℝ 2 f u) (hg:ContDiffOn ℝ 2 g u) (α:Fin 4) :
    coherentDerivativeDot α (fun x=>f x+g x) p=
      coherentDerivativeDot α f p+coherentDerivativeDot α g p := by
  have hfAt (x:XYDot) (hx:x∈u) := (hf x hx).contDiffAt (hu.mem_nhds hx)
  have hgAt (x:XYDot) (hx:x∈u) := (hg x hx).contDiffAt (hu.mem_nhds hx)
  have hfd (x:XYDot) (hx:x∈u) : DifferentiableAt ℝ f x :=
    (hfAt x hx).differentiableAt (by norm_num)
  have hgd (x:XYDot) (hx:x∈u) : DifferentiableAt ℝ g x :=
    (hgAt x hx).differentiableAt (by norm_num)
  fin_cases α
  · rfl
  · exact partial_add_dot (hfd p hp) (hgd p hp)
  · exact partial_add_dot (hfd p hp) (hgd p hp)
  · change coherentPartialDot axisYDot (coherentPartialDot axisXDot (fun x=>f x+g x)) p=_
    have he : coherentPartialDot axisXDot (fun x=>f x+g x)=ᶠ[𝓝 p]
        (fun x=>coherentPartialDot axisXDot f x+coherentPartialDot axisXDot g x) := by
      filter_upwards [hu.mem_nhds hp] with x hx
      exact partial_add_dot (hfd x hx) (hgd x hx)
    calc
      _ = coherentPartialDot axisYDot
          (fun x=>coherentPartialDot axisXDot f x+coherentPartialDot axisXDot g x) p :=
        congrArg (fun D:XYDot→L[ℝ]ℂ=>D axisYDot) he.fderiv_eq
      _ = _ := partial_add_dot (partial_diff_of_C2_dot (hfAt p hp))
        (partial_diff_of_C2_dot (hgAt p hp))

theorem coherentDerivative_sum_C2_dot {ι:Type*} (S:Finset ι) (f:ι→XYDot→ℂ)
    {u:Set XYDot} (hu:IsOpen u) (hF:∀ k∈S,ContDiffOn ℝ 2 (f k) u)
    {p:XYDot} (hp:p∈u) (α:Fin 4) :
    ContDiffOn ℝ 2 (fun x=>∑ k∈S,f k x) u ∧
      coherentDerivativeDot α (fun x=>∑ k∈S,f k x) p=
        ∑ k∈S,coherentDerivativeDot α (f k) p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      constructor
      · exact contDiffOn_const
      · fin_cases α <;> simp [coherentDerivativeDot,coherentPartialDot]
        rw [show coherentPartialDot axisXDot (fun _ => 0) = (fun _ => 0) by funext; simp [coherentPartialDot]]
        simp
  | @insert k S hk ih =>
      obtain ⟨hS,hD⟩:=ih (fun j hj=>hF j (Finset.mem_insert_of_mem hj))
      have hkC:=hF k (Finset.mem_insert_self _ _)
      simp only [Finset.sum_insert hk]
      exact ⟨hkC.add hS,(coherentDerivative_add_C2_dot hu hp hkC hS α).trans
        (by rw [hD])⟩

/-- Scalar physical band form differentiation on actual finite Hermite
support. No derivative of the operator family in operator norm. -/
theorem actualBand_pair_derivative_dot {d i j:ℕ}
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d) {O:Set XYDot}
    (hO:IsOpen O) (hE:∀ k,ContDiffOn ℝ 2 (fun p=>coherentPhysicalEntryDot (U p) k) O)
    (v u:PhysicalH d) (hv:Flandrin.Graph.Band ((2:ℝ)^i) v)
    (hu:Flandrin.Graph.Band ((2:ℝ)^j) u)
    {p:XYDot} (hp:p∈O) (α:Fin 4) :
    ContDiffOn ℝ 2 (fun x=>⟪v,U x u⟫) O ∧
      coherentDerivativeDot α (fun x=>⟪v,U x u⟫) p=
        ⟪v,finiteBandMatrixOperatorDot (physicalEntryDerivativeDot U p α)
          (dyadicBandModesDot d j) (dyadicBandModesDot d i) u⟫ := by
  let S:=dyadicBandModesDot d j
  let T:=dyadicBandModesDot d i
  let B:=fun k:CoherentModePairDot d=>conj (bargmann d v k.2)*(bargmann d u k.1)
  let f:=fun (k:CoherentModePairDot d) (p:XYDot)=>B k*coherentPhysicalEntryDot (U p) k
  have hsum (A:CoherentModePairDot d→ℂ) :
      (∑ k∈S ×ˢ T,B k*A k)=⟪v,finiteBandMatrixOperatorDot A S T u⟫ := by
    rw [finiteBandMatrixOperator_apply_dot,inner_sum,Finset.sum_product,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [inner_smul_right,←inner_conj_symm,physicalHermite_coeff_dot]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [physicalHermite_coeff_dot]
    unfold B
    ring
  have he (x:XYDot) : ⟪v,U x u⟫=∑ k∈S ×ˢ T,f k x := by
    calc
      _ = ⟪∑ l∈T,(bargmann d v l) • physicalHermite l,
          U x (∑ k∈S,(bargmann d u k) • physicalHermite k)⟫ := by
        congr 1
        · exact actualBand_support_expansion_dot v hv
        · rw [←actualBand_support_expansion_dot u hu]
      _ = _ := by
        simp only [sum_inner,map_sum,map_smul,inner_smul_left,inner_sum,inner_smul_right]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        unfold f B coherentPhysicalEntryDot
        ring
  have hF (k:CoherentModePairDot d) (_:k∈S ×ˢ T) : ContDiffOn ℝ 2 (f k) O :=
    contDiffOn_const.mul (hE k)
  obtain ⟨hC,hD⟩:=coherentDerivative_sum_C2_dot (S ×ˢ T) f hO hF hp α
  refine ⟨hC.congr (fun x _=>he x),?_⟩
  rw [show (fun x=>⟪v,U x u⟫)=(fun x=>∑ k∈S ×ˢ T,f k x) from funext he,hD]
  simp only [f,coherentDerivative_const_mul_dot]
  exact hsum (physicalEntryDerivativeDot U p α)

theorem separated_of_finite_HS_dot {d:ℕ} {a r q C0:ℝ}
    (ha:0<a) (hr:0<r) (hq1:q<1) (hC0:0≤C0)
    (U:XYDot→PhysicalH d→L[ℂ]PhysicalH d)
    (hE:∀ k,ContDiffOn ℝ 2 (fun p=>coherentPhysicalEntryDot (U p) k) (Metric.ball 0 r))
    (hHS:∀ p∈Metric.ball (0:XYDot) r,∀ α:Fin 4,∀ S:Finset (CoherentModePairDot d),
      (∑ k∈S,‖outputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k‖^2 ≤
        C0^2*(1/(1-q))^(2*d)) ∧
      (∑ k∈S,‖inputWeightMatrixDot a (physicalEntryDerivativeDot U p α) k‖^2 ≤
        C0^2*(1/(1-q))^(2*d))) :
    ∀ i j:ℕ,∀ v u:PhysicalH d,
      Flandrin.Graph.Band ((2:ℝ)^i) v → Flandrin.Graph.Band ((2:ℝ)^j) u →
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j) →
      ContDiffOn ℝ 2 (fun p=>⟪v,U p u⟫) (Metric.ball 0 r) ∧
      ∀ p∈Metric.ball (0:XYDot) r,∀ α:Fin 4,
        ‖coherentDerivativeDot α (fun x=>⟪v,U x u⟫) p‖≤
          (C0*(1/(1-q))^d)*Real.exp (-(a/2)*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖) := by
  let C:=C0*(1/(1-q))^d
  have hC:0≤C:=by unfold C; positivity
  have hCsq:C^2=C0^2*(1/(1-q))^(2*d):=by
    unfold C
    rw [mul_pow,←pow_mul,Nat.mul_comm d 2]
  intro i j v u hv hu hsep
  let O:=Metric.ball (0:XYDot) r
  have hO:IsOpen O:=Metric.isOpen_ball
  have hzero: (0:XYDot)∈O:=by simpa [O] using hr
  refine ⟨(actualBand_pair_derivative_dot U hO hE v u hv hu hzero 0).1,?_⟩
  intro p hp α
  let A:=physicalEntryDerivativeDot U p α
  let S:=dyadicBandModesDot d j
  let T:=dyadicBandModesDot d i
  have hS:∀ k∈S,inEnergyBandDot ((2:ℝ)^j) k:=
    fun k hk=>(dyadicBandModes_mem_iff_dot k).mp hk
  have hT:∀ k∈T,inEnergyBandDot ((2:ℝ)^i) k:=
    fun k hk=>(dyadicBandModes_mem_iff_dot k).mp hk
  obtain ⟨hOut,hIn⟩:=hHS p hp α (S ×ˢ T)
  rw [←hCsq] at hOut hIn
  have hOp : ‖finiteBandMatrixOperatorDot A S T‖≤
      C*Real.exp (-(a/2)*max ((2:ℝ)^i) ((2:ℝ)^j)) := by
    rcases le_total ((2:ℝ)^j) ((2:ℝ)^i) with hji|hij
    · rw [min_eq_right hji,max_eq_left hji] at hsep
      rw [max_eq_left hji]
      have h:=outputSeparatedBand_from_HS_dot ha.le hC A S T hS hT hsep hOut
      convert h using 2; congr 1; ring
    · rw [min_eq_left hij,max_eq_right hij] at hsep
      rw [max_eq_right hij]
      have h:=inputSeparatedBand_from_HS_dot ha.le hC A S T hS hT hsep hIn
      convert h using 2; congr 1; ring
  rw [(actualBand_pair_derivative_dot U hO hE v u hv hu hp α).2]
  calc
    _ ≤ ‖v‖*‖finiteBandMatrixOperatorDot A S T u‖:=norm_inner_le_norm _ _
    _ ≤ ‖v‖*(‖finiteBandMatrixOperatorDot A S T‖*‖u‖):=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖v‖*((C*Real.exp (-(a/2)*max ((2:ℝ)^i) ((2:ℝ)^j)))*‖u‖):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOp (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- Literal manuscript (5.4), before mask integration and Schur
assembly: both separated energy orientations, all four derivatives,
the author's physical Band and the actual local coherent pairing. -/
theorem actualNormalized_pointwise_separated_band_dot {d:ℕ}
    (P Q:Matrix (IndexP d) (IndexP d) ℝ) (hP:P.IsHermitian) (hQ:Q.IsHermitian)
    {a t:ℝ} (ha:0<a) (ht:0<t) :
    ∃ r C c:ℝ,0<r ∧ r≤t ∧ 0≤C ∧ 0<c ∧
      ∀ U:XYDot→PhysicalH d→L[ℂ]PhysicalH d,
      ActualCoherentPairingOnDot P Q U (Metric.ball 0 r) →
      ∀ i j:ℕ,∀ v u:PhysicalH d,
      Flandrin.Graph.Band ((2:ℝ)^i) v → Flandrin.Graph.Band ((2:ℝ)^j) u →
      8*min ((2:ℝ)^i) ((2:ℝ)^j)≤max ((2:ℝ)^i) ((2:ℝ)^j) →
      ContDiffOn ℝ 2 (fun p=>⟪v,U p u⟫) (Metric.ball 0 r) ∧
      ∀ p∈Metric.ball (0:XYDot) r,∀ α:Fin 4,
        ‖coherentDerivativeDot α (fun x=>⟪v,U x u⟫) p‖≤
          C*Real.exp (-c*max ((2:ℝ)^i) ((2:ℝ)^j))*(‖v‖*‖u‖) := by
  obtain ⟨r,q,C0,hr,hrt,hq0,hq1,hC0,hJ,hHS⟩ :=
    actualNormalized_derivative_HS_dot P Q hP hQ ha ht
  let C:=C0*(1/(1-q))^d
  have hC:0≤C:=by unfold C; positivity
  refine ⟨r,C,a/2,hr,hrt,hC,by positivity,?_⟩
  intro U hpair
  have hE (k:CoherentModePairDot d) :=
    actualPhysicalEntry_contDiffOn_dot P Q U Metric.isOpen_ball hpair hJ k
  exact separated_of_finite_HS_dot ha hr hq1 hC0 U hE (hHS U hpair)

#print axioms actualBand_support_expansion_dot
#print axioms actualBand_projection_dot
#print axioms actualPhysicalEntry_contDiffOn_dot
#print axioms coherentDerivative_sum_C2_dot
#print axioms actualBand_pair_derivative_dot
#print axioms actualNormalized_pointwise_separated_band_dot
end Wigner.SupplementPV
