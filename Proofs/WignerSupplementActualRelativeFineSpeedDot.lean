module
public import WignerSupplementActualCompactGramAnalyticFamilyDot

@[expose] public section

/-! Actual normalized relative-scale speed and finite word
left-log derivative bounds. The coarse frame is fixed;
fine reparameterization has an explicit small scalar
derivative. Actual finite products preserve the generated
Lie subalgebra and give the expected adjoint multiplication
and logarithmic product formula. A fixed left factor and a
fixed suffix conjugation yield the exact reserve motion
left body used by moving TV. No ambient inverse norm. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperMatrixLeftBody_affineParameter_dot {d : ℕ} (Z : ℝ→Mat d)
    (c «λ» t : ℝ) (hZ : DifferentiableAt ℝ Z (c+«λ»*t)) :
    paperMatrixLeftBodyDot (fun u=>Z (c+«λ»*u)) t=«λ» • paperMatrixLeftBodyDot Z (c+«λ»*t) := by
  have hInner : HasDerivAt (fun u : ℝ=>c+«λ»*u) «λ» t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul «λ»).const_add c
  have h : HasDerivAt (fun u=>Z (c+«λ»*u)) («λ» • deriv Z (c+«λ»*t)) t := hZ.hasDerivAt.scomp t hInner
  unfold paperMatrixLeftBodyDot
  rw [h.deriv,mul_smul_comm]

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ z : G,q (z:Mat d)=z)

/-- Literal normalized speed of a finer affine motion in
the same coarse frame. λ is the actual fine/coarse ratio,
not a reselected frame or a postulated small vector. -/
theorem paperActualNormalizedFineSpeed_dot (Z : ℝ→Mat d) (c «λ» t M : ℝ)
    (hZ : DifferentiableAt ℝ Z (c+«λ»*t))
    (hD : paperMatrixLeftBodyDot Z (c+«λ»*t)∈G)
    (hM : ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z (c+«λ»*t))‖≤M) :
    paperMatrixLeftBodyDot (fun u=>Z (c+«λ»*u)) t∈G ∧
    ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (fun u=>Z (c+«λ»*u)) t)‖≤|«λ»| *M := by
  rw [paperMatrixLeftBody_affineParameter_dot Z c «λ» t hZ]
  refine ⟨G.smul_mem _ hD,?_⟩
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)

include hq in
/-- Actual adjoint of product is reversed composition of
the true normalized adjoints. Preservation is only needed
on actual G and is proved for the product. -/
theorem paperActualBasisAdjoint_mul_curve_dot (U V : ℝ→Mat d) (t : ℝ)
    (hU : ∀ w∈G,paperMatrixAdjointDot U t w∈G)
    (hV : ∀ w∈G,paperMatrixAdjointDot V t w∈G) :
    paperActualBasisAdjointDot G b q (fun x=>U x*V x) t =
      paperActualBasisAdjointDot G b q V t * paperActualBasisAdjointDot G b q U t ∧
    (∀ w∈G,paperMatrixAdjointDot (fun x=>U x*V x) t w∈G) := by
  have he (w : Mat d) : paperMatrixAdjointDot (fun x=>U x*V x) t w =
      paperMatrixAdjointDot V t (paperMatrixAdjointDot U t w) := by
    simp only [paperMatrixAdjoint_apply_dot,Matrix.mul_inv_rev]
    noncomm_ring
  constructor
  · ext a i
    change paperActualBasisAdjointDot G b q _ _ a i = paperActualBasisAdjointDot G b q V t
      (paperActualBasisAdjointDot G b q U t a) i
    simp only [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot]
    have hmem : paperBasisAmbientEmbeddingDot G b a∈G := (b.equivFun.symm a).property
    rw [paperBasisEmbedding_coordinate_mem_dot G b q hq _ (hU _ hmem),he]
  · intro w hw
    rw [he]
    exact hV _ (hU w hw)

include hq in
/-- Exact normalized ordinary left-body product identity in
the same genuine frame. -/
theorem paperActualBasisLeftBody_mul_curve_dot (U V : ℝ→Mat d) (t : ℝ)
    (hU' : DifferentiableAt ℝ U t) (hV' : DifferentiableAt ℝ V t) (hu : IsUnit (U t))
    (hDU : paperMatrixLeftBodyDot U t∈G) (hDV : paperMatrixLeftBodyDot V t∈G)
    (hVPres : ∀ w∈G,paperMatrixAdjointDot V t w∈G) :
    paperMatrixLeftBodyDot (fun x=>U x*V x) t∈G ∧
    paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (fun x=>U x*V x) t) =
      paperActualBasisAdjointDot G b q V t
        (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot U t)) +
      paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot V t) := by
  rw [paperMatrixLeftBody_mul_dot U V t hU' hV' hu]
  constructor
  · exact G.add_mem (hVPres _ hDU) hDV
  · rw [map_add,paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,
      paperBasisEmbedding_coordinate_mem_dot G b q hq _ hDU,paperMatrixAdjoint_apply_dot]

def paperActualMatrixTimeWordDot {I : Type*} (s : List I) (Z : I→ℝ→Mat d) (t : ℝ) : Mat d :=
  List.rec 1 (fun i _ tail=>Z i t*tail) s

@[simp] theorem paperActualMatrixTimeWord_nil_dot {I : Type*} (Z : I→ℝ→Mat d) (t : ℝ) :
    paperActualMatrixTimeWordDot [] Z t=1 := rfl

@[simp] theorem paperActualMatrixTimeWord_cons_dot {I : Type*} (i : I) (s : List I)
    (Z : I→ℝ→Mat d) (t : ℝ) : paperActualMatrixTimeWordDot (i::s) Z t=Z i t*paperActualMatrixTimeWordDot s Z t := rfl

include hq in
/-- True finite product bound in one fixed frame. The norm
of the actual normalized inverse adjoint is ≤M^length;
the actual normalized ordinary left body is bounded by
M^length times the sum of the actual letter speed bounds.
Both preservation and body membership are genuine. -/
theorem paperActualMatrixTimeWord_normalized_bounds_dot {I : Type*}
    (s : List I) (Z : I→ℝ→Mat d) (t M : ℝ) (hM : 1≤M) (e : I→ℝ)
    (hZ : ∀ i∈s,DifferentiableAt ℝ (Z i) t)
    (hU : ∀ i∈s,IsUnit (Z i t))
    (hD : ∀ i∈s,paperMatrixLeftBodyDot (Z i) t∈G)
    (hPres : ∀ i∈s,∀ w∈G,paperMatrixAdjointDot (Z i) t w∈G)
    (hAdj : ∀ i∈s,‖paperActualBasisAdjointDot G b q (Z i) t‖≤M)
    (he : ∀ i∈s,0≤e i ∧
      ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (Z i) t)‖≤e i) :
    DifferentiableAt ℝ (paperActualMatrixTimeWordDot s Z) t ∧
    IsUnit (paperActualMatrixTimeWordDot s Z t) ∧
    paperMatrixLeftBodyDot (paperActualMatrixTimeWordDot s Z) t∈G ∧
    (∀ w∈G,paperMatrixAdjointDot (paperActualMatrixTimeWordDot s Z) t w∈G) ∧
    ‖paperActualBasisAdjointDot G b q (paperActualMatrixTimeWordDot s Z) t‖≤M^s.length ∧
    ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (paperActualMatrixTimeWordDot s Z) t)‖≤
      M^s.length*(s.map e).sum := by
  induction s with
  | nil =>
    have hD₀ : paperMatrixLeftBodyDot (fun _ : ℝ=>(1:Mat d)) t=0 := by
      have hconst : deriv (fun _ : ℝ => (1:Mat d)) t = 0 := (hasDerivAt_const t _).deriv
      rw [paperMatrixLeftBodyDot,hconst,mul_zero]
    have hA₀ : paperActualBasisAdjointDot G b q (fun _ : ℝ=>(1:Mat d)) t=1 := by
      exact paperActualBasisAdjoint_zero_dot G b q hq (fun _ : ℝ => (1:Mat d)) rfl
    have hNil : paperActualMatrixTimeWordDot [] Z = (fun _ : ℝ => (1:Mat d)) := rfl
    rw [hNil,hD₀,hA₀,List.length_nil,pow_zero,List.map_nil,List.sum_nil,mul_zero]
    refine ⟨differentiableAt_const _,isUnit_one,G.zero_mem,?_,?_,?_⟩
    · intro w hw
      simpa [paperMatrixAdjoint_apply_dot] using hw
    · exact (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ (Fin m→ℝ)‖≤1)
    · simp
  | cons i s ih =>
    have hi : i∈i::s := by simp
    have hh := ih (fun j hj=>hZ j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hU j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hD j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hPres j (List.mem_cons_of_mem _ hj))
      (fun j hj=>hAdj j (List.mem_cons_of_mem _ hj))
      (fun j hj=>he j (List.mem_cons_of_mem _ hj))
    let V := paperActualMatrixTimeWordDot s Z
    have hBody := paperActualBasisLeftBody_mul_curve_dot G b q hq (Z i) V t
      (hZ i hi) hh.1 (hU i hi) (hD i hi) hh.2.2.1 hh.2.2.2.1
    have hAd := paperActualBasisAdjoint_mul_curve_dot G b q hq (Z i) V t
      (hPres i hi) hh.2.2.2.1
    refine ⟨(hZ i hi).mul hh.1,(hU i hi).mul hh.2.1,hBody.1,hAd.2,?_,?_⟩
    · change ‖paperActualBasisAdjointDot G b q (fun u=>Z i u*V u) t‖≤M^(s.length+1)
      rw [hAd.1,pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul hh.2.2.2.2.1 (hAdj i hi)
        (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) _))
    · change ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (fun u=>Z i u*V u) t)‖≤
        M^(s.length+1)*(e i+(s.map e).sum)
      rw [hBody.2]
      have hSum : 0≤(s.map e).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact (he j (List.mem_cons_of_mem _ hj)).1
      calc
        _ ≤ ‖paperActualBasisAdjointDot G b q V t
                (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (Z i) t))‖+
              ‖paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot V t)‖ := norm_add_le _ _
        _ ≤ M^s.length*e i+M^s.length*(s.map e).sum :=
          add_le_add (((paperActualBasisAdjointDot G b q V t).le_opNorm _).trans
            (mul_le_mul hh.2.2.2.2.1 (he i hi).2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hM) _)))
            hh.2.2.2.2.2
        _ = M^s.length*(e i+(s.map e).sum) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (Nat.le_succ _))
          (add_nonneg (he i hi).1 hSum)

include hq in
/-- A fixed left factor has zero left-log derivative, and
a fixed right suffix contributes its actual inverse
conjugation. This is the exact reserve shift with frozen
left factor A(0)^-1 and frozen suffix B, including B^-1
in the left factor when needed. -/
theorem paperActualMatrixLeftBody_constants_translate_dot (Z : ℝ→Mat d) (A B : Mat d) (t : ℝ)
    (hZ : DifferentiableAt ℝ Z t) (hZu : IsUnit (Z t)) (hA : IsUnit A) (_hB : IsUnit B)
    (hD : paperMatrixLeftBodyDot Z t∈G)
    (hPres : ∀ w∈G,B⁻¹*w*B∈G) :
    paperMatrixLeftBodyDot (fun u=>A*Z u*B) t∈G ∧
    paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (fun u=>A*Z u*B) t) =
      paperActualBasisAdjointDot G b q (fun _ : ℝ=>B) t
        (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z t)) := by
  have hD₀ (a : Mat d) : paperMatrixLeftBodyDot (fun _ : ℝ=>a) t=0 := by
    have hconst : deriv (fun _ : ℝ => a) t = 0 := (hasDerivAt_const t _).deriv
    rw [paperMatrixLeftBodyDot,hconst,mul_zero]
  let U := fun u=>A*Z u
  have hU : DifferentiableAt ℝ U t := (differentiableAt_const _).mul hZ
  have hUu : IsUnit (U t) := hA.mul hZu
  have hDU : paperMatrixLeftBodyDot U t=paperMatrixLeftBodyDot Z t := by
    rw [paperMatrixLeftBody_mul_dot (fun _ : ℝ=>A) Z t (differentiableAt_const _) hZ hA,hD₀]
    simp
  change paperMatrixLeftBodyDot (fun u=>U u*B) t∈G ∧ _
  rw [paperMatrixLeftBody_mul_dot U (fun _ : ℝ=>B) t hU (differentiableAt_const _) hUu,hDU,hD₀,add_zero]
  refine ⟨hPres _ hD,?_⟩
  rw [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,
    paperBasisEmbedding_coordinate_mem_dot G b q hq _ hD,paperMatrixAdjoint_apply_dot]

#print axioms paperMatrixLeftBody_affineParameter_dot
#print axioms paperActualNormalizedFineSpeed_dot
#print axioms paperActualBasisAdjoint_mul_curve_dot
#print axioms paperActualBasisLeftBody_mul_curve_dot
#print axioms paperActualMatrixTimeWord_normalized_bounds_dot
#print axioms paperActualMatrixLeftBody_constants_translate_dot
end Flandrin.Graph
