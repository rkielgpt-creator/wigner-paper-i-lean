module
public import WignerSupplementActualIntrinsicStreetSignedFieldReceiptsDot

@[expose] public section

/-! Genuine intrinsic normalized group-point and left-increment
calculus. Every normalized adjoint is the transport of the
actual chart conjugation derivative on the same preserved
subspace. Products, inverses, and the affine time chain rule
are actual group identities. No ambient coordinate inverse
bound or full tangent-space rank is used. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

structure IntrinsicBasisGroupPointDot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (a : G) (M : ℝ) : Prop where
  conj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0
  conjInv : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0
  forward : ∀ v∈P,oneParamActualGroupAdDot C a v∈P
  inverse : ∀ v∈P,oneParamActualGroupAdDot C a⁻¹ v∈P
  forwardBound : ‖intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C a)‖≤M
  inverseBound : ‖intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C a⁻¹)‖≤M

theorem intrinsicBasisEmbedding_mem_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (v : Fin m→ℝ) :
    intrinsicBasisAmbientEmbeddingDot P B v∈P := (B.equivFun.symm v).property

theorem intrinsicBasisTransport_comp_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (A D : E→L[ℝ]E) (hD : ∀ v∈P,D v∈P) :
    intrinsicBasisAdjointTransportCLMDot P B q (A.comp D)=
      (intrinsicBasisAdjointTransportCLMDot P B q A)*
      (intrinsicBasisAdjointTransportCLMDot P B q D) := by
  apply ContinuousLinearMap.ext
  intro v
  change _ = (intrinsicBasisAdjointTransportCLMDot P B q A) ((intrinsicBasisAdjointTransportCLMDot P B q D) v)
  simp only [intrinsicBasisAdjointTransport_apply_dot,
    ContinuousLinearMap.comp_apply]
  rw [intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq _
    (hD _ (intrinsicBasisEmbedding_mem_dot P B v))]

theorem intrinsicBasisGroupPoint_inv_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) {a : G} {M : ℝ}
    (ha : IntrinsicBasisGroupPointDot C P B q a M) :
    IntrinsicBasisGroupPointDot C P B q a⁻¹ M :=
  ⟨ha.conjInv,by simpa only [inv_inv] using ha.conj,
    ha.inverse,by simpa only [inv_inv] using ha.forward,
    ha.inverseBound,by simpa only [inv_inv] using ha.forwardBound⟩

/-- Both actual adjoints of an ordered product preserve P, and
their true normalized caps multiply in their appropriate order. -/
theorem intrinsicBasisGroupPoint_mul_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    {a b : G} {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (ha : IntrinsicBasisGroupPointDot C P B q a M)
    (hb : IntrinsicBasisGroupPointDot C P B q b N) :
    IntrinsicBasisGroupPointDot C P B q (a*b) (M*N) := by
  have hF := oneParamActualGroupAd_mul_dot C ha.conj hb.conj
  have hI := oneParamActualGroupAd_mul_dot C hb.conjInv ha.conjInv
  refine ⟨(oneParamActualGroupConjugation_mul_hasFDerivAt_dot C ha.conj hb.conj).differentiableAt,
    ?_,?_,?_,?_,?_⟩
  · rw [mul_inv_rev]
    exact (oneParamActualGroupConjugation_mul_hasFDerivAt_dot C hb.conjInv ha.conjInv).differentiableAt
  · intro v hv
    rw [hF,ContinuousLinearMap.comp_apply]
    exact ha.forward _ (hb.forward v hv)
  · intro v hv
    rw [mul_inv_rev,hI,ContinuousLinearMap.comp_apply]
    exact hb.inverse _ (ha.inverse v hv)
  · rw [hF,intrinsicBasisTransport_comp_dot P B q hq _ _ hb.forward]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ha.forwardBound hb.forwardBound (norm_nonneg _) hM)
  · rw [mul_inv_rev,hI,intrinsicBasisTransport_comp_dot P B q hq _ _ ha.inverse]
    calc
      _≤N*M := (norm_mul_le _ _).trans
        (mul_le_mul hb.inverseBound ha.inverseBound (norm_nonneg _) hN)
      _=M*N := mul_comm _ _

structure IntrinsicBasisPathPointDot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (t M V : ℝ) : Prop where
  continuous : ContinuousAt Z t
  point : IntrinsicBasisGroupPointDot C P B q (Z t) M
  left : ∃ w : Fin m→ℝ,
    HasDerivAt (fun u : ℝ=>C.chart ((Z t)⁻¹*Z (t+u)))
      (intrinsicBasisAmbientEmbeddingDot P B w) 0 ∧ ‖w‖≤V

theorem intrinsicBasisPathPoint_speed_mono_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) {Z : ℝ→G} {t M V W : ℝ}
    (h : IntrinsicBasisPathPointDot C P B q Z t M V) (hVW : V≤W) :
    IntrinsicBasisPathPointDot C P B q Z t M W := by
  obtain ⟨w,hw,hB⟩ := h.left
  exact ⟨h.continuous,h.point,⟨w,hw,hB.trans hVW⟩⟩

/-- The true normalized coordinate of conjugation of an embedded
vector. Its image remains in the actual generated subspace. -/
theorem intrinsicBasisTransport_embedding_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (A : E→L[ℝ]E) (hA : ∀ v∈P,A v∈P) (w : Fin m→ℝ) :
    intrinsicBasisAmbientEmbeddingDot P B (intrinsicBasisAdjointTransportCLMDot P B q A w)=
      A (intrinsicBasisAmbientEmbeddingDot P B w) := by
  rw [intrinsicBasisAdjointTransport_apply_dot,intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq _
    (hA _ (intrinsicBasisEmbedding_mem_dot P B w))]

/-- Left body of a true group product in one fixed actual frame.
The second path's inverse adjoint is the suffix action. -/
theorem intrinsicBasisPathPoint_mul_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    {Z W : ℝ→G} {t M N A D : ℝ} (hM : 0≤M) (hN : 0≤N)
    (hZ : IntrinsicBasisPathPointDot C P B q Z t M A)
    (hW : IntrinsicBasisPathPointDot C P B q W t N D) :
    IntrinsicBasisPathPointDot C P B q (fun s=>Z s*W s) t (M*N) (N*A+D) := by
  obtain ⟨u,hu,hU⟩ := hZ.left
  obtain ⟨v,hv,hV⟩ := hW.left
  let R := intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C (W t)⁻¹)
  have hE := intrinsicBasisTransport_embedding_dot P B q hq _ hW.point.inverse u
  have hDerv := oneParamActualProduct_leftIncrement_hasDerivAt_dot C Z W t _ _
    hZ.continuous hW.continuous hW.point.conjInv hu hv
  refine ⟨hZ.continuous.mul hW.continuous,
    intrinsicBasisGroupPoint_mul_dot C P B q hq hM hN hZ.point hW.point,⟨R u+v,?_,?_⟩⟩
  · rw [map_add,show intrinsicBasisAmbientEmbeddingDot P B (R u)=_ from hE]
    exact hDerv
  · calc
      ‖R u+v‖≤‖R u‖+‖v‖ := norm_add_le _ _
      _≤‖R‖*‖u‖+‖v‖ := add_le_add (R.le_opNorm u) le_rfl
      _≤N*A+D := add_le_add (mul_le_mul hW.point.inverseBound hU (norm_nonneg _) hN) hV

/-- Actual inverse path, with the negative forward-adjoint
action on the original left velocity. -/
theorem intrinsicBasisPathPoint_inv_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    {Z : ℝ→G} {t M A : ℝ} (hM : 0≤M)
    (hZ : IntrinsicBasisPathPointDot C P B q Z t M A) :
    IntrinsicBasisPathPointDot C P B q (fun s=>(Z s)⁻¹) t M (M*A) := by
  obtain ⟨u,hu,hU⟩ := hZ.left
  let R := intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C (Z t))
  have hE := intrinsicBasisTransport_embedding_dot P B q hq _ hZ.point.forward u
  have hDerv := oneParamActualInverse_leftIncrement_hasDerivAt_dot C Z t _
    hZ.continuous hZ.point.conj hu
  refine ⟨hZ.continuous.inv,intrinsicBasisGroupPoint_inv_dot C P B q hZ.point,⟨-(R u),?_,?_⟩⟩
  · rw [map_neg,show intrinsicBasisAmbientEmbeddingDot P B (R u)=_ from hE]
    exact hDerv
  · rw [norm_neg]
    exact (R.le_opNorm u).trans (mul_le_mul hZ.point.forwardBound hU (norm_nonneg _) hM)

/-- Actual affine clock in an actual scaled half-curve. The
normalized left velocity gains exactly the affine slope. -/
theorem intrinsicBasisPathPoint_affine_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (Z : ℝ→G) (hZ : Continuous Z) (c d t M : ℝ)
    (hLocal : IntrinsicActualLocalCurvePointDot C P Z (c+d*t))
    (hL : ‖intrinsicActualBasisLeftBodyDot C B q Z (c+d*t)‖≤M)
    (hF : ‖intrinsicActualBasisForwardAdjointDot C P B q Z (c+d*t)‖≤M)
    (hI : ‖intrinsicActualBasisInverseAdjointDot C P B q Z (c+d*t)‖≤M) :
    IntrinsicBasisPathPointDot C P B q (fun s=>Z (c+d*s)) t M (|d| *M) := by
  let x := c+d*t
  let u := intrinsicActualBasisLeftBodyDot C B q Z x
  have hE : intrinsicBasisAmbientEmbeddingDot P B u=intrinsicCurveLeftBodyDot C Z x :=
    intrinsicBasisEmbedding_coordinate_of_mem_dot P B q hq _ hLocal.left
  have hClock : HasDerivAt (fun s : ℝ=>d*s) d 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul d
  have hDeriv := hLocal.leftIncrement.scomp_of_eq 0 hClock (by simp)
  have hEq : (fun s : ℝ=>C.chart ((Z x)⁻¹*Z (x+s)))∘(fun s=>d*s)=
      fun s=>C.chart ((Z (c+d*t))⁻¹*Z (c+d*(t+s))) := by
    funext s
    change C.chart ((Z x)⁻¹*Z (x+d*s))=C.chart ((Z x)⁻¹*Z (c+d*(t+s)))
    rw [show x+d*s=c+d*(t+s) by dsimp [x]; ring]
  rw [hEq] at hDeriv
  refine ⟨(hZ.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt,
    ⟨hLocal.conj,hLocal.conjInv,hLocal.forward,hLocal.inverse,hF,hI⟩,⟨d•u,?_,?_⟩⟩
  · rw [map_smul,hE]
    exact hDeriv
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)

/-- Both literal signs are handled by actual inversion, not a
reflection of the original argument. A single common M≥1
bounds both signs' point adjoints and their left speeds. -/
theorem intrinsicBasisPathPoint_signedAffine_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (Z : ℝ→G) (hZ : Continuous Z) (b : Bool) (c d t M : ℝ) (hM : 1≤M)
    (hLocal : IntrinsicActualLocalCurvePointDot C P Z (c+d*t))
    (hL : ‖intrinsicActualBasisLeftBodyDot C B q Z (c+d*t)‖≤M)
    (hF : ‖intrinsicActualBasisForwardAdjointDot C P B q Z (c+d*t)‖≤M)
    (hI : ‖intrinsicActualBasisInverseAdjointDot C P B q Z (c+d*t)‖≤M) :
    IntrinsicBasisPathPointDot C P B q
      (fun s=>if b then Z (c+d*s) else (Z (c+d*s))⁻¹) t M (M^2*|d|) := by
  have h₀ := intrinsicBasisPathPoint_affine_dot C P B q hq Z hZ c d t M hLocal hL hF hI
  have hn := zero_le_one.trans hM
  cases b
  · change IntrinsicBasisPathPointDot C P B q (fun s=>(Z (c+d*s))⁻¹) t M (M^2*|d|)
    apply intrinsicBasisPathPoint_speed_mono_dot C P B q
      (intrinsicBasisPathPoint_inv_dot C P B q hq hn h₀)
    rw [show M*(|d| *M)=M^2*|d| by ring]
  · change IntrinsicBasisPathPointDot C P B q (fun s=>Z (c+d*s)) t M (M^2*|d|)
    apply intrinsicBasisPathPoint_speed_mono_dot C P B q h₀
    calc
      |d| *M=M*|d| := mul_comm _ _
      _≤M^2*|d| := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hn (sub_nonneg.mpr hM)]) (abs_nonneg _)

#print axioms intrinsicBasisEmbedding_mem_dot
#print axioms intrinsicBasisTransport_comp_dot
#print axioms intrinsicBasisGroupPoint_inv_dot
#print axioms intrinsicBasisGroupPoint_mul_dot
#print axioms intrinsicBasisPathPoint_speed_mono_dot
#print axioms intrinsicBasisTransport_embedding_dot
#print axioms intrinsicBasisPathPoint_mul_dot
#print axioms intrinsicBasisPathPoint_inv_dot
#print axioms intrinsicBasisPathPoint_affine_dot
#print axioms intrinsicBasisPathPoint_signedAffine_dot
end Wigner.Supplement51.Parametric
