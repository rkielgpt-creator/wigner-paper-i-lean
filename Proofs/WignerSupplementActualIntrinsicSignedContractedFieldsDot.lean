module
public import WignerSupplementActualIntrinsicUniformHalfAndPureFieldsDot
public import WignerSupplementOneParameterActualSignedAtomsGeomSeriesDot

@[expose] public section

/-! Matrix-free actual signed contracted letter fields. The
positive right body is the true forward conjugation of the
actual left body; the inverse letter's true right increment
is minus the original left body. The fixed coordinate
contraction contributes its scale once. Optical's existing
generic signed field coefficient bounds and actual series
receiver therefore apply unchanged. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

def intrinsicContractedSignedCurveDot (Z : ℝ→G) (b : Bool) (a : ℝ) (t : ℝ) : G :=
  if b then Z (a*t) else (Z (a*t))⁻¹

theorem intrinsicContractedSignedCurve_continuous_dot (Z : ℝ→G) (hZ : Continuous Z)
    (b : Bool) (a : ℝ) : Continuous (intrinsicContractedSignedCurveDot Z b a) := by
  cases b
  · exact (hZ.comp (continuous_const.mul continuous_id)).inv
  · exact hZ.comp (continuous_const.mul continuous_id)

def intrinsicContractedSignedRightAmbientDot (Z : ℝ→G) (b : Bool) (a t : ℝ) : E :=
  a • (if b then intrinsicCurveForwardAdjointDot C Z (a*t)
    (intrinsicCurveLeftBodyDot C Z (a*t))
    else -(intrinsicCurveLeftBodyDot C Z (a*t)))

/-- True signed right increment, through identity, with physical
contraction a. For the inverse letter its right increment is
literally the inverse of the original positive left increment. -/
theorem intrinsicContractedSignedCurve_rightIncrement_hasDerivAt_dot
    (P : Submodule ℝ E) (Z : ℝ→G) (hZ : Continuous Z)
    (b : Bool) (a t : ℝ) (h : IntrinsicActualLocalCurvePointDot C P Z (a*t)) :
    HasDerivAt (fun u : ℝ=>C.chart (intrinsicContractedSignedCurveDot Z b a (t+u)*
      (intrinsicContractedSignedCurveDot Z b a t)⁻¹))
      (intrinsicContractedSignedRightAmbientDot C Z b a t) 0 := by
  let B := fun u : ℝ=>(Z (a*t))⁻¹*Z (a*t+u)
  have hc : ContinuousAt B 0 := by
    have hs : ContinuousAt (fun u : ℝ=>a*t+u) 0 := continuousAt_const.add continuousAt_id
    exact continuousAt_const.mul
      ((show ContinuousAt Z (a*t+0) by simpa only [add_zero] using hZ.continuousAt).comp hs)
  have hB₀ : B 0=1 := by simp [B]
  have hs : HasDerivAt (fun u : ℝ=>a*u) a 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul a
  cases b
  · have hi := oneParamActualInverseIncrement_hasDerivAt_dot C B
      (intrinsicCurveLeftBodyDot C Z (a*t)) hB₀ hc h.leftIncrement
    have hd := hi.scomp_of_eq 0 hs (by simp)
    have heq : (fun u : ℝ=>C.chart ((B u)⁻¹)) ∘ (fun u=>a*u)=
        fun u : ℝ=>C.chart (intrinsicContractedSignedCurveDot Z false a (t+u)*
          (intrinsicContractedSignedCurveDot Z false a t)⁻¹) := by
      funext u
      change C.chart (((Z (a*t))⁻¹*Z (a*t+a*u))⁻¹)=
        C.chart ((Z (a*(t+u)))⁻¹*((Z (a*t))⁻¹)⁻¹)
      rw [mul_add,mul_inv_rev,inv_inv]
    rw [heq] at hd
    exact hd
  · have hp := oneParamActualRightIncrement_hasDerivAt_dot C Z (a*t)
      (intrinsicCurveLeftBodyDot C Z (a*t)) hZ.continuousAt h.conj h.leftIncrement
    have hd := hp.scomp_of_eq 0 hs (by simp)
    have heq : (fun u : ℝ=>C.chart (Z (a*t+u)*(Z (a*t))⁻¹)) ∘ (fun u=>a*u)=
        fun u : ℝ=>C.chart (intrinsicContractedSignedCurveDot Z true a (t+u)*
          (intrinsicContractedSignedCurveDot Z true a t)⁻¹) := by
      funext u
      change C.chart (Z (a*t+a*u)*(Z (a*t))⁻¹)=C.chart (Z (a*(t+u))*(Z (a*t))⁻¹)
      rw [mul_add]
    rw [heq] at hd
    exact hd

/-- The actual signed atom's right body is in the actual
generated subspace; both of its real current conjugations
preserve that same subspace and are differentiable. -/
theorem intrinsicContractedSignedCurve_local_data_dot
    (P : Submodule ℝ E) (Z : ℝ→G) (b : Bool) (a t : ℝ)
    (h : IntrinsicActualLocalCurvePointDot C P Z (a*t)) :
    intrinsicContractedSignedRightAmbientDot C Z b a t∈P ∧
    (∀ v : E,v∈P → oneParamActualGroupAdDot C (intrinsicContractedSignedCurveDot Z b a t) v∈P) ∧
    (∀ v : E,v∈P → oneParamActualGroupAdDot C (intrinsicContractedSignedCurveDot Z b a t)⁻¹ v∈P) ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (intrinsicContractedSignedCurveDot Z b a t)) 0 ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (intrinsicContractedSignedCurveDot Z b a t)⁻¹) 0 := by
  cases b
  · refine ⟨P.smul_mem a (P.neg_mem h.left),h.inverse,?_,h.conjInv,?_⟩
    · simpa only [intrinsicContractedSignedCurveDot,Bool.false_eq_true,ite_false,inv_inv] using! h.forward
    · simpa only [intrinsicContractedSignedCurveDot,Bool.false_eq_true,ite_false,inv_inv] using h.conj
  · exact ⟨P.smul_mem a (h.forward _ h.left),h.forward,h.inverse,h.conj,h.conjInv⟩

/-- Actual signed normalized adjoint is exactly the generic
contracted field from the actual positive forward and inverse
adjoints. -/
theorem intrinsicContractedSignedAdjoint_actual_eq_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (b : Bool) (a t : ℝ) :
    intrinsicBasisAdjointTransportCLMDot P B q
      (oneParamActualGroupAdDot C (intrinsicContractedSignedCurveDot Z b a t))=
    oneParamContractedAdjointAtomDot
      (intrinsicActualBasisForwardAdjointDot C P B q Z)
      (intrinsicActualBasisInverseAdjointDot C P B q Z) b a t := by
  cases b <;> rfl

/-- Actual signed normalized right-body equality, using the
coordinate embedding inverse ONLY on the true original left
body in the actual generated subspace. -/
theorem intrinsicContractedSignedRightBody_actual_eq_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ v : P,q (v:E)=v)
    (Z : ℝ→G) (b : Bool) (a t : ℝ)
    (h : IntrinsicActualLocalCurvePointDot C P Z (a*t)) :
    intrinsicBasisAmbientCoordinateDot B q (intrinsicContractedSignedRightAmbientDot C Z b a t)=
      oneParamContractedRightBodyAtomDot
        (intrinsicActualBasisForwardAdjointDot C P B q Z)
        (intrinsicActualBasisLeftBodyDot C B q Z) b a t := by
  cases b
  · simp only [intrinsicContractedSignedRightAmbientDot,oneParamContractedRightBodyAtomDot,
      Bool.false_eq_true,ite_false,intrinsicActualBasisLeftBodyDot,map_smul,map_neg]
  · simp only [intrinsicContractedSignedRightAmbientDot,oneParamContractedRightBodyAtomDot,
      ite_true,map_smul,intrinsicActualBasisForwardAdjointDot,intrinsicActualBasisLeftBodyDot,
      intrinsicBasisAdjointTransport_apply_dot]
    rw [intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq _ h.left]

/-- Uniform true geometric, analytic and actual series bounds
for all real ratios in [0,1] and both signs in a fixed-rank
family. This consumes the existing generic all-ranks signed
atom coefficient theorem, not a second convolution proof. -/
theorem intrinsicActualSignedFields_uniform_series_dot {Q : Type*} {m : ℕ}
    (v : Q→ℝ→Fin m→ℝ) (R U : Q→ℝ→(Fin m→ℝ)→L[ℝ](Fin m→ℝ))
    (r : ℝ) (hr : 0<r)
    (hv : IntrinsicUniformAnalyticFieldDot v r)
    (hR : IntrinsicUniformAnalyticFieldDot R r)
    (hU : IntrinsicUniformAnalyticFieldDot U r) :
    ∃ s D K : ℝ,0<s ∧ s≤r ∧ 0≤D ∧ 1≤K ∧ s≤1/(2*K) ∧
      ∀ p b a,a∈Icc (0:ℝ) 1→
        let A := oneParamContractedAdjointAtomDot (R p) (U p) b a
        let w := oneParamContractedRightBodyAtomDot (R p) (v p) b a
        (∀ n,‖ordinaryTaylorCoeffDot A n‖≤D*K^n ∧ ‖ordinaryTaylorCoeffDot w n‖≤D*K^n) ∧
        ∀ t∈Ioo (-s) s,
          AnalyticAt ℝ A t ∧ AnalyticAt ℝ w t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A)).sum t=A t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w)).sum t=w t := by
  obtain ⟨Cv,Kv,hCv,hKv,hvG⟩ := hv.geometric
  obtain ⟨Cr,Kr,hCr,hKr,hRG⟩ := hR.geometric
  obtain ⟨Cu,Ku,hCu,hKu,hUG⟩ := hU.geometric
  let C₀ := Cv+Cr+Cu
  let K₀ := max Kv (max Kr Ku)
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  have hK₀ : 1≤K₀ := hKv.trans (le_max_left _ _)
  have hV (p : Q) (n : ℕ) : ‖ordinaryTaylorCoeffDot (v p) n‖≤C₀*K₀^n :=
    (hvG p n).trans (mul_le_mul (by dsimp [C₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKv) (le_max_left _ _) n) (by positivity) hC₀)
  have hF (p : Q) (n : ℕ) : ‖ordinaryTaylorCoeffDot (R p) n‖≤C₀*K₀^n :=
    (hRG p n).trans (mul_le_mul (by dsimp [C₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKr) ((le_max_left Kr Ku).trans (le_max_right Kv _)) n)
      (by positivity) hC₀)
  have hI (p : Q) (n : ℕ) : ‖ordinaryTaylorCoeffDot (U p) n‖≤C₀*K₀^n :=
    (hUG p n).trans (mul_le_mul (by dsimp [C₀]; linarith)
      (pow_le_pow_left₀ (zero_le_one.trans hKu) ((le_max_right Kr Ku).trans (le_max_right Kv _)) n)
      (by positivity) hC₀)
  obtain ⟨D,K,hD,hK,hAtoms⟩ := oneParamSignedContractedAtoms_all_ranks_geometric_dot m hC₀ hK₀
  let s := min r (1/(2*K))
  have hs : 0<s := lt_min hr (by positivity)
  have hsr : s≤r := min_le_left _ _
  have hsK : s≤1/(2*K) := min_le_right _ _
  have hk₀ : 0<K := zero_lt_one.trans_le hK
  have hHalf : 1/(2*K)≤K⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0<2*K)).mpr
    calc
      (1:ℝ)≤2 := by norm_num
      _ = K⁻¹*(2*K) := by rw [show K⁻¹*(2*K)=2*(K⁻¹*K) by ring,
        inv_mul_cancel₀ hk₀.ne',mul_one]
  have hsK' := hsK.trans hHalf
  refine ⟨s,D,K,hs,hsr,hD,hK,hsK,?_⟩
  intro p b a ha
  let A := oneParamContractedAdjointAtomDot (R p) (U p) b a
  let w := oneParamContractedRightBodyAtomDot (R p) (v p) b a
  have h₀ : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  let datum : OneParamThreeFieldGeomDatumDot m C₀ K₀ :=
    ⟨v p,R p,U p,hv.analytic p 0 h₀,hR.analytic p 0 h₀,hU.analytic p 0 h₀,
      hV p,hF p,hI p⟩
  have hB (n : ℕ) : ‖ordinaryTaylorCoeffDot A n‖≤D*K^n ∧
      ‖ordinaryTaylorCoeffDot w n‖≤D*K^n := hAtoms m le_rfl datum b a ha n
  have hAna (t : ℝ) (ht : t∈Ioo (-s) s) : AnalyticAt ℝ A t ∧ AnalyticAt ℝ w t := by
    have hClock : a*t∈Ioo (-r) r := by
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg ha.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (abs_lt.mpr ht)).trans_le hsr
    exact oneParamContractedAtoms_analytic_dot (R p) (U p) (v p) b a t
      (hv.analytic p _ hClock) (hR.analytic p _ hClock) (hU.analytic p _ hClock)
  refine ⟨hB,?_⟩
  intro t ht
  exact ⟨(hAna t ht).1,(hAna t ht).2,
    oneParamActualGeomSeries_on_fixed_interval_dot A s D K hs hD hK hsK'
      (fun y hy=>(hAna y hy).1) (fun n=>(hB n).1) t ht,
    oneParamActualGeomSeries_on_fixed_interval_dot w s D K hs hD hK hsK'
      (fun y hy=>(hAna y hy).2) (fun n=>(hB n).2) t ht⟩

#print axioms intrinsicContractedSignedCurve_continuous_dot
#print axioms intrinsicContractedSignedCurve_rightIncrement_hasDerivAt_dot
#print axioms intrinsicContractedSignedCurve_local_data_dot
#print axioms intrinsicContractedSignedAdjoint_actual_eq_dot
#print axioms intrinsicContractedSignedRightBody_actual_eq_dot
#print axioms intrinsicActualSignedFields_uniform_series_dot
end Wigner.Supplement51.Parametric
