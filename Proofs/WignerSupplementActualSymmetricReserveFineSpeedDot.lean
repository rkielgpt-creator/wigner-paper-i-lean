module
public import WignerSupplementActualRelativeFineSpeedDot

@[expose] public section

/-! Actual common bounded signed half fields and literal
symmetric YXY fine motion in the same coarse frame. The
normalization never changes when the fine parameter shrinks.
The actual inverse sign uses the true inverse curve, and the
reserve left shift is the true frozen-suffix conjugation.
No ambient inverse norm or implicit full rank. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set Ring
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperMatrixLeftBody_inverse_dot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ)
    (hZ : DifferentiableAt ℝ Z t) (hU : IsUnit (Z t)) :
    paperMatrixLeftBodyDot (fun s=>(Z s)⁻¹) t= -paperMatrixRightBodyDot Z t := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have h := inv_deriv hZ.hasDerivAt hU
  unfold paperMatrixLeftBodyDot paperMatrixRightBodyDot
  rw [h.deriv,Matrix.nonsing_inv_nonsing_inv _ hd,mul_neg]
  congr 1
  calc
    _ = ((Z t*(Z t)⁻¹)*deriv Z t)*(Z t)⁻¹ := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hd,Matrix.one_mul]

theorem paperActualBasisAdjoint_inverse_atom_dot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G) (Z : ℝ→Mat d) (t : ℝ) (hU : IsUnit (Z t)) :
    paperActualBasisAdjointDot G b q (fun s=>(Z s)⁻¹) t =
      paperActualBasisRightAdjointDot G b q (Z t) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  ext a i
  simp only [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,paperMatrixAdjoint_apply_dot,
    paperActualBasisRightAdjoint_apply_dot,Matrix.nonsing_inv_nonsing_inv _ hd]

/-- Actual fixed-frame signed half-data on a common local
interval. Bounds are on genuine normalized operators and
ordinary left bodies, not on the ambient conjugations. -/
structure PaperSignedLeftAtomBoundDot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (Z : P→ℝ→Mat d) (I : Set ℝ) (M : ℝ) : Prop where
  localData : ∀ p sign t,t∈I → AnalyticAt ℝ (paperSignedPureCurveDot (Z p) sign) t ∧
    IsUnit (paperSignedPureCurveDot (Z p) sign t) ∧
    paperMatrixLeftBodyDot (paperSignedPureCurveDot (Z p) sign) t∈G
  preserve : ∀ p sign t,t∈I → ∀ w∈G,
    paperMatrixAdjointDot (paperSignedPureCurveDot (Z p) sign) t w∈G
  adjointBound : ∀ p sign t,t∈I →
    ‖paperActualBasisAdjointDot G (b p) q (paperSignedPureCurveDot (Z p) sign) t‖≤M
  leftBound : ∀ p sign t,t∈I →
    ‖paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (paperSignedPureCurveDot (Z p) sign) t)‖≤M

theorem paperActualBasisHalfData_signedLeftBounds_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : P→ℝ→Mat d) (T : ℝ) (hT : 0<T)
    (hData : PaperActualBasisPureDataDot G b q Z (Ioo (-T) T)) :
    ∃ r M : ℝ, 0<r ∧ r≤T/2 ∧ 1≤M ∧ PaperSignedLeftAtomBoundDot G b q Z (Ioo (-r) r) M := by
  let A := fun p=>paperActualBasisAdjointDot G (b p) q (Z p)
  have hAa (p : P) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (A p) t :=
    paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) t
      (hData.localData p t ht).1 (hData.localData p t ht).2.1
  have hA₀ (p : P) : A p 0=1 := paperActualBasisAdjoint_zero_dot G (b p) q hq _ (hData.origin p)
  obtain ⟨D,hD,hD'⟩ := hData.adjointBound 1
  have hDeriv : ∀ p t,t∈Ioo (-T) T → ‖deriv (A p) t‖≤D := by
    intro p t ht
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hD' p t ht
  obtain ⟨r,MB,hr,hrT,hMB,hB⟩ := paperUniformNearIdentity_inverse_dot A T hT hA₀ hAa ⟨D,hD,hDeriv⟩
  obtain ⟨MA,hMA,hA'⟩ := hData.adjointBound 0
  obtain ⟨V,hV,hV'⟩ := hData.ordinaryBound 0
  let M := 1+MA+MB+V+MB*V
  have hM : 1≤M := by dsimp [M]; nlinarith only [hMA,hMB,hV,mul_nonneg hMB hV]
  have hSub (t : ℝ) (ht : t∈Ioo (-r) r) : t∈Ioo (-T) T :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hAu (p : P) (t : ℝ) (ht : t∈Ioo (-r) r) : IsUnit (A p t) := (hB p t (abs_lt.mpr ht).le).1
  have hRight (p : P) (t : ℝ) (ht : t∈Ioo (-r) r) :
      paperMatrixRightBodyDot (Z p) t∈G ∧
      paperBasisAmbientCoordinateDot G (b p) q (paperMatrixRightBodyDot (Z p) t)=
        Ring.inverse (A p t) (paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)) :=
    paperActualBasisRightBody_eq_inverse_action_dot G (b p) q hq (Z p) t
      (hData.localData p t (hSub t ht)).2.1 (hData.preserve p t (hSub t ht))
      (hAu p t ht) (hData.localData p t (hSub t ht)).2.2
  refine ⟨r,M,hr,hrT,hM,?_⟩
  constructor
  · intro p sign t ht
    have hl := hData.localData p t (hSub t ht)
    cases sign
    · have hI : IsUnit ((Z p t)⁻¹) := by rw [Matrix.nonsing_inv_eq_ringInverse]; exact hl.2.1.ringInverse
      refine ⟨paperMatrixInverse_analyticAt_unit_dot _ _ hl.1 hl.2.1,hI,?_⟩
      simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false,paperMatrixLeftBody_inverse_dot _ _ hl.1.differentiableAt hl.2.1]
      exact G.neg_mem (hRight p t ht).1
    · exact hl
  · intro p sign t ht w hw
    have hl := hData.localData p t (hSub t ht)
    cases sign
    · simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false,paperMatrixAdjoint_apply_dot,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hl.2.1)]
      exact (paperActualBasisAdjoint_inverse_conj_dot G (b p) q hq (Z p) t hl.2.1
        (hData.preserve p t (hSub t ht)) (hAu p t ht) w hw).1
    · exact hData.preserve p t (hSub t ht) w hw
  · intro p sign t ht
    have hl := hData.localData p t (hSub t ht)
    cases sign
    · simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false]
      rw [paperActualBasisAdjoint_inverse_atom_dot G (b p) q (Z p) t hl.2.1,
        paperActualBasisRightAdjoint_eq_inverse_dot G (b p) q hq (Z p) t hl.2.1
          (hData.preserve p t (hSub t ht)) (hAu p t ht)]
      exact ((hB p t (abs_lt.mpr ht).le).2).trans (by dsimp [M]; nlinarith only [hMA,hMB,hV,mul_nonneg hMB hV])
    · have hh : ‖A p t‖≤MA := by simpa only [iteratedDeriv_zero] using hA' p t (hSub t ht)
      exact hh.trans (by dsimp [M]; nlinarith only [hMA,hMB,hV,mul_nonneg hMB hV])
  · intro p sign t ht
    have hl := hData.localData p t (hSub t ht)
    have hh : ‖paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)‖≤V := by
      simpa only [iteratedDeriv_zero] using hV' p t (hSub t ht)
    cases sign
    · simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false]
      rw [paperMatrixLeftBody_inverse_dot _ _ hl.1.differentiableAt hl.2.1,map_neg,norm_neg,(hRight p t ht).2]
      exact (((Ring.inverse (A p t)).le_opNorm _).trans
        (mul_le_mul (hB p t (abs_lt.mpr ht).le).2 hh (norm_nonneg _) hMB)).trans
        (by dsimp [M]; nlinarith only [hMA,hMB,hV,mul_nonneg hMB hV])
    · exact hh.trans (by dsimp [M]; nlinarith only [hMA,hMB,hV,mul_nonneg hMB hV])

/-- The literal actual symmetric atom is Y(y)X(x)Y(y) or its
actual inverse, with affine normalized arguments. -/
def paperSignedSymmetricAffineAtomDot {d : ℕ} (X Y : ℝ→Mat d) (sign : Bool)
    (cx «λx» cy «λy» : ℝ) : ℝ→Mat d :=
  fun t=>if sign then Y (cy+«λy»*t)*X (cx+«λx»*t)*Y (cy+«λy»*t)
    else (Y (cy+«λy»*t)*X (cx+«λx»*t)*Y (cy+«λy»*t))⁻¹

theorem paperSignedSymmetricAffineAtom_word_dot {d : ℕ} (X Y : ℝ→Mat d) (sign : Bool)
    (cx «λx» cy «λy» : ℝ) :
    paperSignedSymmetricAffineAtomDot X Y sign cx «λx» cy «λy» =
      paperActualMatrixTimeWordDot [false,true,false]
        (fun axis t=>if axis then paperSignedPureCurveDot X sign (cx+«λx»*t)
          else paperSignedPureCurveDot Y sign (cy+«λy»*t)) := by
  funext t
  cases sign <;> simp [paperSignedSymmetricAffineAtomDot,paperSignedPureCurveDot,
    Matrix.mul_inv_rev,mul_assoc]

/-- Actual symmetric atom speed with simultaneous affine
motion. For an x-only reserved fine factor «λy»=0 and the gain
is M⁴|«λx»|; for y-only «λx»=0 it is 2M⁴|«λy»|. Both actual signs
are covered by the same bound. -/
theorem paperActualSignedSymmetricAffineAtom_speed_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ w : G,q (w:Mat d)=w) (Z : P→ℝ→Mat d) (I : Set ℝ) (M : ℝ) (hM : 1≤M)
    (hData : PaperSignedLeftAtomBoundDot G b q Z I M)
    (px py : P) (hb : b px=b py) (sign : Bool)
    (cx «λx» cy «λy» t : ℝ) (hx : cx+«λx»*t∈I) (hy : cy+«λy»*t∈I) :
    let A := paperSignedSymmetricAffineAtomDot (Z px) (Z py) sign cx «λx» cy «λy»
    DifferentiableAt ℝ A t ∧ IsUnit (A t) ∧ paperMatrixLeftBodyDot A t∈G ∧
    (∀ w∈G,paperMatrixAdjointDot A t w∈G) ∧
    ‖paperActualBasisAdjointDot G (b px) q A t‖≤M^3 ∧
    ‖paperBasisAmbientCoordinateDot G (b px) q (paperMatrixLeftBodyDot A t)‖≤M^4*(|«λx»|+2*|«λy»|) := by
  let X := paperSignedPureCurveDot (Z px) sign
  let Y := paperSignedPureCurveDot (Z py) sign
  let word := fun axis : Bool=>fun u : ℝ=>if axis then X (cx+«λx»*u) else Y (cy+«λy»*u)
  let e := fun axis : Bool=>if axis then |«λx»| *M else |«λy»| *M
  have hX := hData.localData px sign (cx+«λx»*t) hx
  have hY := hData.localData py sign (cy+«λy»*t) hy
  have hXspeed := paperActualNormalizedFineSpeed_dot G (b px) q X cx «λx» t M hX.1.differentiableAt hX.2.2
    (hData.leftBound px sign _ hx)
  have hYspeed := paperActualNormalizedFineSpeed_dot G (b py) q Y cy «λy» t M hY.1.differentiableAt hY.2.2
    (hData.leftBound py sign _ hy)
  have hXline : DifferentiableAt ℝ (fun u=>X (cx+«λx»*u)) t :=
    hX.1.differentiableAt.comp t ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have hYline : DifferentiableAt ℝ (fun u=>Y (cy+«λy»*u)) t :=
    hY.1.differentiableAt.comp t ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
  have hWord := paperActualMatrixTimeWord_normalized_bounds_dot G (b px) q hq [false,true,false] word t M hM e
    (fun i _=>by
      cases i
      · simpa [word] using hYline
      · simpa [word] using hXline)
    (fun i _=>by
      cases i
      · simpa [word,Y] using hY.2.1
      · simpa [word,X] using hX.2.1)
    (fun i _=>by
      cases i
      · simpa [word] using hYspeed.1
      · simpa [word] using hXspeed.1)
    (fun i _ w hw=>by
      cases i
      · simpa [word,paperMatrixAdjointDot] using hData.preserve py sign (cy+«λy»*t) hy w hw
      · simpa [word,paperMatrixAdjointDot] using hData.preserve px sign (cx+«λx»*t) hx w hw)
    (fun i _=>by
      cases i
      · simpa [word,paperActualBasisAdjointDot,paperMatrixAdjointDot,hb] using hData.adjointBound py sign (cy+«λy»*t) hy
      · simpa [word,paperActualBasisAdjointDot,paperMatrixAdjointDot] using hData.adjointBound px sign (cx+«λx»*t) hx)
    (fun i _=>by
      cases i
      · exact ⟨by simp [e]; positivity,by simpa [word,e,hb] using hYspeed.2⟩
      · exact ⟨by simp [e]; positivity,by simpa [word,e] using hXspeed.2⟩)
  rw [paperSignedSymmetricAffineAtom_word_dot]
  refine ⟨hWord.1,hWord.2.1,hWord.2.2.1,hWord.2.2.2.1,?_,?_⟩
  · simpa using hWord.2.2.2.2.1
  · refine hWord.2.2.2.2.2.trans (le_of_eq ?_)
    simp [e,List.sum_cons]
    ring

/-- The actual reserve shift h(u)=B⁻¹ A(0)⁻¹ A(u) B
starts at identity and has normalized left speed bounded
by the true fixed suffix adjoint norm times actual fine
atom speed, in the same coarse frame. -/
theorem paperActualReserveShift_leftSpeed_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ w : G,q (w:Mat d)=w) (A : ℝ→Mat d) (B : Mat d) (t D M : ℝ)
    (hA₀ : IsUnit (A 0)) (hB : IsUnit B) (hAt : IsUnit (A t)) (hA : DifferentiableAt ℝ A t)
    (hD : paperMatrixLeftBodyDot A t∈G)
    (hPres : ∀ w∈G,B⁻¹*w*B∈G)
    (hDnorm : ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot A t)‖≤D)
    (hAnorm : ‖paperActualBasisAdjointDot G b q (fun _ : ℝ=>B) t‖≤M) :
    let h := fun u=>B⁻¹*(A 0)⁻¹*A u*B
    h 0=1 ∧ DifferentiableAt ℝ h t ∧ IsUnit (h t) ∧ paperMatrixLeftBodyDot h t∈G ∧
      ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h t)‖≤M*D := by
  let C := B⁻¹*(A 0)⁻¹
  let h := fun u=>C*A u*B
  have hC : IsUnit C := by
    dsimp only [C]
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact hB.ringInverse.mul hA₀.ringInverse
  have h₀ : h 0=1 := by
    dsimp only [h,C]
    have hdA := (Matrix.isUnit_iff_isUnit_det _).mp hA₀
    have hdB := (Matrix.isUnit_iff_isUnit_det _).mp hB
    rw [mul_assoc B⁻¹,Matrix.nonsing_inv_mul _ hdA,Matrix.mul_one,Matrix.nonsing_inv_mul _ hdB]
  have hh := paperActualMatrixLeftBody_constants_translate_dot G b q hq A C B t hA hAt hC hB hD hPres
  refine ⟨h₀,((differentiableAt_const _).mul hA).mul (differentiableAt_const _),
    (hC.mul hAt).mul hB,hh.1,?_⟩
  rw [hh.2]
  exact ((paperActualBasisAdjointDot G b q (fun _ : ℝ=>B) t).le_opNorm _).trans
    (mul_le_mul hAnorm hDnorm (norm_nonneg _) ((norm_nonneg _).trans hAnorm))

#print axioms paperMatrixLeftBody_inverse_dot
#print axioms paperActualBasisAdjoint_inverse_atom_dot
#print axioms paperActualBasisHalfData_signedLeftBounds_dot
#print axioms paperSignedSymmetricAffineAtom_word_dot
#print axioms paperActualSignedSymmetricAffineAtom_speed_dot
#print axioms paperActualReserveShift_leftSpeed_dot
end Flandrin.Graph
