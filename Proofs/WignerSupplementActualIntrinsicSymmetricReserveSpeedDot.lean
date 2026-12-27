module
public import WignerSupplementActualIntrinsicNormalizedPointSpeedDot

@[expose] public section

/-! Uniform actual same-frame half-field point caps, literal
signed palindromic Y X Y paths, and the actual reserve shift
by the inverse of its frozen three-atom suffix. There is no
ambient inverse norm or abstract Lie-group replacement. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

structure IntrinsicBasisHalfFieldBoundDot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : Bool→ℝ→G) (R M : ℝ) : Prop where
  continuous : ∀ a,Continuous (Z a)
  localData : ∀ a t,t∈Ioo (-R) R→IntrinsicActualLocalCurvePointDot C P (Z a) t
  leftBound : ∀ a t,t∈Ioo (-R) R→‖intrinsicActualBasisLeftBodyDot C B q (Z a) t‖≤M
  forwardBound : ∀ a t,t∈Ioo (-R) R→‖intrinsicActualBasisForwardAdjointDot C P B q (Z a) t‖≤M
  inverseBound : ∀ a t,t∈Ioo (-R) R→‖intrinsicActualBasisInverseAdjointDot C P B q (Z a) t‖≤M

/-- A common M is chosen from the already proved actual
zeroth derivative bounds of the same family, before the
frame, physical scales or reserve parameters are selected. -/
theorem intrinsicBasisHalfFieldBound_uniform_dot {Q : Type*} {m : ℕ}
    (P : Q→Submodule ℝ E) (B : ∀ p : Q,Module.Basis (Fin m) ℝ (P p))
    (q : ∀ p : Q,E→ₗ[ℝ]P p) (Z : Q→Bool→ℝ→G) (R : ℝ)
    (hData : ∀ p a,IntrinsicGeneratedCurveDataDot C (P p) (Z p a))
    (hLocal : ∀ p a t,t∈Ioo (-R) R→IntrinsicActualLocalCurvePointDot C (P p) (Z p a) t)
    (hLeft : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisLeftBodyDot C (B p.1) (q p.1) (Z p.1 p.2)) R)
    (hFwd : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisForwardAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)) R)
    (hInv : IntrinsicUniformAnalyticFieldDot
      (fun p : Q×Bool=>intrinsicActualBasisInverseAdjointDot C (P p.1) (B p.1) (q p.1) (Z p.1 p.2)) R) :
    ∃ M : ℝ,1≤M ∧ ∀ p,IntrinsicBasisHalfFieldBoundDot C (P p) (B p) (q p) (Z p) R M := by
  obtain ⟨ML,_,hL⟩ := hLeft.jets 0
  obtain ⟨MF,_,hF⟩ := hFwd.jets 0
  obtain ⟨MI,_,hI⟩ := hInv.jets 0
  let M := max 1 (max ML (max MF MI))
  have hML : ML≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hMF : MF≤M := (le_max_left MF MI).trans ((le_max_right ML _).trans (le_max_right 1 _))
  have hMI : MI≤M := (le_max_right MF MI).trans ((le_max_right ML _).trans (le_max_right 1 _))
  refine ⟨M,le_max_left _ _,fun p=>⟨fun a=>(hData p a).actual.continuous,hLocal p,?_,?_,?_⟩⟩
  · intro a t ht
    exact (by simpa only [iteratedDeriv_zero] using hL (p,a) t ht :
      ‖intrinsicActualBasisLeftBodyDot C (B p) (q p) (Z p a) t‖≤ML).trans hML
  · intro a t ht
    exact (by simpa only [iteratedDeriv_zero] using hF (p,a) t ht :
      ‖intrinsicActualBasisForwardAdjointDot C (P p) (B p) (q p) (Z p a) t‖≤MF).trans hMF
  · intro a t ht
    exact (by simpa only [iteratedDeriv_zero] using hI (p,a) t ht :
      ‖intrinsicActualBasisInverseAdjointDot C (P p) (B p) (q p) (Z p a) t‖≤MI).trans hMI

def intrinsicSignedSymmetricAffineAtomDot (X Y : ℝ→G) (b : Bool)
    (cx dx cy dy s : ℝ) : G :=
  let x := X (cx+dx*s)
  let y := Y (cy+dy*s)
  if b then y*x*y else (y*x*y)⁻¹

/-- The actual symmetric word has its two half-Y letters
and one X letter, with the same true sign on all three.
The estimate is M⁴ times the sum of the literal slopes. -/
theorem intrinsicBasisSignedSymmetricAffineAtom_speed_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (Z : Bool→ℝ→G) (R M : ℝ) (hM : 1≤M)
    (hData : IntrinsicBasisHalfFieldBoundDot C P B q Z R M)
    (b : Bool) (cx dx cy dy s : ℝ)
    (hx : cx+dx*s∈Ioo (-R) R) (hy : cy+dy*s∈Ioo (-R) R) :
    IntrinsicBasisPathPointDot C P B q
      (intrinsicSignedSymmetricAffineAtomDot (Z true) (Z false) b cx dx cy dy) s
        (M^3) (M^4*(|dx|+2*|dy|)) := by
  let A := fun t=>if b then Z true (cx+dx*t) else (Z true (cx+dx*t))⁻¹
  let Y := fun t=>if b then Z false (cy+dy*t) else (Z false (cy+dy*t))⁻¹
  have hA : IntrinsicBasisPathPointDot C P B q A s M (M^2*|dx|) :=
    intrinsicBasisPathPoint_signedAffine_dot C P B q hq (Z true) (hData.continuous true)
      b cx dx s M hM (hData.localData true _ hx) (hData.leftBound true _ hx)
      (hData.forwardBound true _ hx) (hData.inverseBound true _ hx)
  have hY : IntrinsicBasisPathPointDot C P B q Y s M (M^2*|dy|) :=
    intrinsicBasisPathPoint_signedAffine_dot C P B q hq (Z false) (hData.continuous false)
      b cy dy s M hM (hData.localData false _ hy) (hData.leftBound false _ hy)
      (hData.forwardBound false _ hy) (hData.inverseBound false _ hy)
  have hMn := zero_le_one.trans hM
  have hYX := intrinsicBasisPathPoint_mul_dot C P B q hq hMn hMn hY hA
  have hYXY := intrinsicBasisPathPoint_mul_dot C P B q hq (mul_nonneg hMn hMn) hMn hYX hY
  have he : (fun t=>Y t*A t*Y t)=intrinsicSignedSymmetricAffineAtomDot (Z true) (Z false) b cx dx cy dy := by
    funext t
    cases b <;> simp [Y,A,intrinsicSignedSymmetricAffineAtomDot,mul_inv_rev,mul_assoc]
  rw [he,show M*M*M=M^3 by ring] at hYXY
  apply intrinsicBasisPathPoint_speed_mono_dot C P B q hYXY
  have h34 : M^3≤M^4 := pow_le_pow_right₀ hM (by norm_num)
  have h24 : M^2≤M^4 := pow_le_pow_right₀ hM (by norm_num)
  calc
    M*(M*(M^2*|dy|)+M^2*|dx|)+M^2*|dy| =
      M^4*|dy|+M^3*|dx|+M^2*|dy| := by ring
    _ ≤ M^4*|dy|+M^4*|dx|+M^4*|dy| :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h34 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right h24 (abs_nonneg _))
    _ = M^4*(|dx|+2*|dy|) := by ring

/-- Actual reserve motion with constant A(0) and frozen suffix
B. Its left increment is the true conjugation by B⁻¹ of the
moving atom's left increment. It is not the derivative of a
substitute group or of an arbitrary ambient chart inverse. -/
theorem intrinsicBasisReserveShift_leftIncrement_dot {m : ℕ} (P : Submodule ℝ E)
    (B : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (A : ℝ→G) (D : G) (s M N V : ℝ) (hN : 0≤N)
    (hA : IntrinsicBasisPathPointDot C P B q A s M V)
    (hD : IntrinsicBasisGroupPointDot C P B q D N) :
    let h := fun u=>D⁻¹*(A 0)⁻¹*A u*D
    h 0=1 ∧ ContinuousAt h s ∧ ∃ w : Fin m→ℝ,
      HasDerivAt (fun u : ℝ=>C.chart ((h s)⁻¹*h (s+u)))
        (intrinsicBasisAmbientEmbeddingDot P B w) 0 ∧ ‖w‖≤N*V := by
  obtain ⟨v,hv,hV⟩ := hA.left
  let h := fun u=>D⁻¹*(A 0)⁻¹*A u*D
  let J := fun u : ℝ=>(A s)⁻¹*A (s+u)
  let R := intrinsicBasisAdjointTransportCLMDot P B q (oneParamActualGroupAdDot C D⁻¹)
  have hJ₀ : J 0=1 := by simp [J]
  have hs : ContinuousAt (fun u : ℝ=>s+u) 0 := continuousAt_const.add continuousAt_id
  have hc : ContinuousAt J 0 :=
    continuousAt_const.mul ((show ContinuousAt A (s+0) by simpa only [add_zero] using hA.continuous).comp hs)
  have hd := oneParamActualConjugatedIncrement_hasDerivAt_dot C D⁻¹ J _ hD.conjInv hJ₀ hc hv
  have he : (fun u : ℝ=>C.chart ((D⁻¹*J u)*(D⁻¹)⁻¹))=
      fun u=>C.chart ((h s)⁻¹*h (s+u)) := by
    funext u
    congr 1
    dsimp only [J,h]
    group
  rw [he] at hd
  have hEmb := intrinsicBasisTransport_embedding_dot P B q hq _ hD.inverse v
  dsimp only
  refine ⟨by group,
    (continuousAt_const.mul hA.continuous).mul continuousAt_const,⟨R v,?_,?_⟩⟩
  · rw [show intrinsicBasisAmbientEmbeddingDot P B (R v)=_ from hEmb]
    exact hd
  · exact (R.le_opNorm v).trans (mul_le_mul hD.inverseBound hV (norm_nonneg _) hN)

#print axioms intrinsicBasisHalfFieldBound_uniform_dot
#print axioms intrinsicBasisSignedSymmetricAffineAtom_speed_dot
#print axioms intrinsicBasisReserveShift_leftIncrement_dot
end Wigner.Supplement51.Parametric
