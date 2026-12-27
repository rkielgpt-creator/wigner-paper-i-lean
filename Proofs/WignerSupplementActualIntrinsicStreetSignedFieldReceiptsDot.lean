module
public import WignerSupplementActualIntrinsicStreetPhysicalRightColumnsDot

@[expose] public section

/-! Select the literal signed scalar letters of the actual
physical positive reserve word from the already constructed
half-curve family in the SAME normalized frame. The common
series radius and coefficient constants do not depend on the
number of reserve blocks, the physical scales, or the letters.
This is a field-receipt connector only; the sampled rank and
the actual Gram proof remain independent. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Matrix Metric
open scoped Topology BigOperators

/-- Restrict only the index set of a uniform analytic
family, keeping the same open interval and all quantitative
bounds. The new family has the same actual field values. -/
theorem IntrinsicUniformAnalyticFieldDot.comp_index_dot {Q T E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : T→ℝ→E} {r : ℝ}
    (h : IntrinsicUniformAnalyticFieldDot f r) (e : Q→T) :
    IntrinsicUniformAnalyticFieldDot (fun p=>f (e p)) r := by
  obtain ⟨A,K,hA,hK,hGeom⟩ := h.geometric
  refine ⟨fun p t ht=>h.analytic (e p) t ht,
    ⟨A,K,hA,hK,fun p n=>hGeom (e p) n⟩,
    fun p t ht=>h.series (e p) t ht,?_⟩
  intro n
  obtain ⟨M,hM,hB⟩ := h.jets n
  exact ⟨M,hM,fun p t ht=>hB (e p) t ht⟩

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The already proved common actual half/pure field data
give a common physical signed-letter coefficient box, with
actual local increment and conjugation data at every
contracted parameter in that same radius. The parameter p
can carry a whole admissible-frame family in a fixed
generated Lie algebra, or any actual collection of such
frames. No rank or determinant premise is involved. -/
theorem intrinsicActualHalfFields_physicalSignedReceipts_dot {Q : Type*} {m : ℕ}
    (P : Q→Submodule ℝ E) (B : ∀ p : Q,Module.Basis (Fin m) ℝ (P p))
    (q : ∀ p : Q,E→ₗ[ℝ]P p) (Z : Q→Bool→ℝ→G)
    (r : ℝ) (hr : 0<r)
    (hData : ∀ p a,IntrinsicGeneratedCurveDataDot C (P p) (Z p a))
    (hLocal : ∀ p a t,t∈Ioo (-r) r→IntrinsicActualLocalCurvePointDot C (P p) (Z p a) t)
    (hLeft : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisLeftBodyDot C (B p.1) (q p.1) (Z p.1 p.2)) r)
    (hFwd : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisForwardAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)) r)
    (hInv : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisInverseAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)) r) :
    ∃ s D K : ℝ,0<s ∧ s≤r ∧ 0≤D ∧ 1≤K ∧ 2*s≤K⁻¹ ∧
      ∀ (N : ℕ) (p : Q) (swap : Bool) (rphys : ℝ),0<rphys →
        ∀ (i j : MaskIndex) (flip : Bool),
        let Zk := fun k : ReserveScalarIndexDot N=>Z p (paperStreetScalarIsXDot swap k.2.2)
        let bk := fun k : ReserveScalarIndexDot N=>paperStreetBlockForwardDot flip k.2.1
        let ak := fun k : ReserveScalarIndexDot N=>paperStreetNormalizedLetterRatioDot rphys i j swap k
        (∀ k,Continuous (Zk k)) ∧
        (∀ k t,t∈Ioo (-s) s→IntrinsicActualLocalCurvePointDot C (P p) (Zk k) (ak k*t)) ∧
        (∀ k n,
          ‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)) n‖≤D*K^n ∧
          ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)) n‖≤D*K^n) ∧
        ∀ k t,t∈Ioo (-s) s →
          let A := intrinsicContractedAdjointFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)
          let w := intrinsicContractedRightFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)
          AnalyticAt ℝ A t ∧ AnalyticAt ℝ w t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A)).sum t=A t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w)).sum t=w t := by
  let Left := fun p : Q×Bool=>intrinsicActualBasisLeftBodyDot C (B p.1) (q p.1) (Z p.1 p.2)
  let Fwd := fun p : Q×Bool=>intrinsicActualBasisForwardAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)
  let Inv := fun p : Q×Bool=>intrinsicActualBasisInverseAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)
  obtain ⟨s,D,K,hs,hsr,hD,hK,hsK,hFields⟩ :=
    intrinsicActualSignedFields_uniform_series_dot Left Fwd Inv r hr hLeft hFwd hInv
  have hKp : 0<K := zero_lt_one.trans_le hK
  have hTwo : 2*s≤K⁻¹ := by
    calc
      _≤2*(1/(2*K)) := mul_le_mul_of_nonneg_left hsK (by norm_num)
      _=K⁻¹ := by field_simp [hKp.ne']
  refine ⟨s,D,K,hs,hsr,hD,hK,hTwo,?_⟩
  intro N p swap rphys hrphys i j flip
  dsimp only
  let Zk := fun k : ReserveScalarIndexDot N=>Z p (paperStreetScalarIsXDot swap k.2.2)
  let bk := fun k : ReserveScalarIndexDot N=>paperStreetBlockForwardDot flip k.2.1
  let ak := fun k : ReserveScalarIndexDot N=>paperStreetNormalizedLetterRatioDot rphys i j swap k
  let F := fun k : ReserveScalarIndexDot N=>(p,paperStreetScalarIsXDot swap k.2.2)
  have ha (k : ReserveScalarIndexDot N) : ak k∈Icc (0:ℝ) 1 := by
    obtain ⟨hk,hk'⟩ := paperStreetNormalizedLetterRatio_pos_le_dot hrphys i j swap k
    exact ⟨hk.le,hk'⟩
  have hAct (k : ReserveScalarIndexDot N) := hFields (F k) (bk k) (ak k) (ha k)
  refine ⟨fun k=>(hData p (F k).2).actual.continuous,?_,fun k n=>(hAct k).1 n,?_⟩
  · intro k t ht
    have hT : ak k*t∈Ioo (-r) r := by
      apply abs_lt.mp
      rw [abs_mul,abs_of_nonneg (ha k).1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (ha k).2).trans_lt (abs_lt.mpr ht)).trans_le hsr
    exact hLocal p (F k).2 _ hT
  · intro k t ht
    exact (hAct k).2 t ht

/-- Restrict the already constructed same-frame half/pure
family to its two half-curve members. The actual scale fields
of F are retained, not recomputed by selecting another frame. -/
theorem intrinsicActualHalfAndPure_physicalSignedReceipts_dot {Q : Type*} {m : ℕ}
    (P : Q→Submodule ℝ E) (B : ∀ p : Q,Module.Basis (Fin m) ℝ (P p))
    (q : ∀ p : Q,E→ₗ[ℝ]P p) (Z : Q→Bool→Bool→ℝ→G)
    (r : ℝ) (hr : 0<r)
    (hData : ∀ p h a,IntrinsicGeneratedCurveDataDot C (P p) (Z p h a))
    (hLocal : ∀ p h a t,t∈Ioo (-r) r→IntrinsicActualLocalCurvePointDot C (P p) (Z p h a) t)
    (hLeft : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool×Bool=>intrinsicActualBasisLeftBodyDot C (B p.1) (q p.1) (Z p.1 p.2.1 p.2.2)) r)
    (hFwd : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool×Bool=>intrinsicActualBasisForwardAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2.1 p.2.2)) r)
    (hInv : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool×Bool=>intrinsicActualBasisInverseAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2.1 p.2.2)) r) :
    ∃ s D K : ℝ,0<s ∧ s≤r ∧ 0≤D ∧ 1≤K ∧ 2*s≤K⁻¹ ∧
      ∀ (N : ℕ) (p : Q) (swap : Bool) (rphys : ℝ),0<rphys →
        ∀ (i j : MaskIndex) (flip : Bool),
        let Zk := fun k : ReserveScalarIndexDot N=>Z p true (paperStreetScalarIsXDot swap k.2.2)
        let bk := fun k : ReserveScalarIndexDot N=>paperStreetBlockForwardDot flip k.2.1
        let ak := fun k : ReserveScalarIndexDot N=>paperStreetNormalizedLetterRatioDot rphys i j swap k
        (∀ k,Continuous (Zk k)) ∧
        (∀ k t,t∈Ioo (-s) s→IntrinsicActualLocalCurvePointDot C (P p) (Zk k) (ak k*t)) ∧
        (∀ k n,
          ‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)) n‖≤D*K^n ∧
          ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)) n‖≤D*K^n) ∧
        ∀ k t,t∈Ioo (-s) s →
          let A := intrinsicContractedAdjointFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)
          let w := intrinsicContractedRightFieldDot C (P p) (B p) (q p) (Zk k) (bk k) (ak k)
          AnalyticAt ℝ A t ∧ AnalyticAt ℝ w t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A)).sum t=A t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w)).sum t=w t := by
  let e : Q×Bool→Q×Bool×Bool := fun p=>(p.1,true,p.2)
  have hL := hLeft.comp_index_dot e
  have hF := hFwd.comp_index_dot e
  have hI := hInv.comp_index_dot e
  exact intrinsicActualHalfFields_physicalSignedReceipts_dot C P B q (fun p a=>Z p true a)
    r hr (fun p a=>hData p true a) (fun p a=>hLocal p true a) hL hF hI

#print axioms IntrinsicUniformAnalyticFieldDot.comp_index_dot
#print axioms intrinsicActualHalfFields_physicalSignedReceipts_dot
#print axioms intrinsicActualHalfAndPure_physicalSignedReceipts_dot
end Wigner.Supplement51.Parametric
