module
public import WignerSupplementUniformActualAdjointDerivativeDot

@[expose] public section

/-! Uniform derivative bounds are preserved by the actual
finite product operations used by the two pure matrix curves.
The second pure curve is literally Y², because restriction of
Y(y)X(x)Y(y) to x=0 is Y(y)². Its normalized left body and
adjoint are exact products of the half-curve quantities. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set Filter
open scoped ContDiff BigOperators Topology

def paperUniformDerivativeBoundDot {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P→ℝ→E) (I : Set ℝ) : Prop :=
  ∀ n : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I → ‖iteratedDeriv n (f p) t‖≤M

theorem paperUniformDerivativeBound_add_dot {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : P→ℝ→E) (I : Set ℝ)
    (hf : ∀ p t, t∈I → ContDiffAt ℝ ∞ (f p) t)
    (hg : ∀ p t, t∈I → ContDiffAt ℝ ∞ (g p) t)
    (hF : paperUniformDerivativeBoundDot f I) (hG : paperUniformDerivativeBoundDot g I) :
    paperUniformDerivativeBoundDot (fun p t => f p t+g p t) I := by
  intro n
  obtain ⟨A,hA,hA'⟩ := hF n
  obtain ⟨B,hB,hB'⟩ := hG n
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro p t ht
  rw [iteratedDeriv_fun_add ((hf p t ht).of_le (by simp)) ((hg p t ht).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hA' p t ht) (hB' p t ht))

theorem paperUniformDerivativeBound_smul_dot {P R E : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module R E] [IsBoundedSMul R E]
    [IsScalarTower ℝ R E]
    (f : P→ℝ→R) (g : P→ℝ→E) (I : Set ℝ)
    (hf : ∀ p t, t∈I → ContDiffAt ℝ ∞ (f p) t)
    (hg : ∀ p t, t∈I → ContDiffAt ℝ ∞ (g p) t)
    (hF : paperUniformDerivativeBoundDot f I) (hG : paperUniformDerivativeBoundDot g I) :
    paperUniformDerivativeBoundDot (fun p t => f p t • g p t) I := by
  classical
  intro n
  choose A hA hA' using hF
  choose B hB hB' using hG
  let M₁ := ∑ i∈Finset.range (n+1), A i
  let M₂ := ∑ i∈Finset.range (n+1), B i
  have hM₁ : 0≤M₁ := Finset.sum_nonneg (fun i _ => hA i)
  have hM₂ : 0≤M₂ := Finset.sum_nonneg (fun i _ => hB i)
  refine ⟨∑ i∈Finset.range (n+1), (n.choose i:ℝ)*M₁*M₂,
    Finset.sum_nonneg (fun i _ => by positivity),?_⟩
  intro p t ht
  have h : iteratedDeriv n (fun s => f p s • g p s) t =
      ∑ i∈Finset.range (n+1), n.choose i •
        (iteratedDeriv i (f p) t • iteratedDeriv (n-i) (g p) t) := by
    change iteratedDeriv n (f p • g p) t = _
    simpa only [iteratedDerivWithin_univ] using
      (iteratedDerivWithin_smul (hx:=Set.mem_univ t) (h:=uniqueDiffOn_univ)
        ((hf p t ht).of_le (by simp : (n:ℕ∞ω)≤∞)).contDiffWithinAt
        ((hg p t ht).of_le (by simp : (n:ℕ∞ω)≤∞)).contDiffWithinAt)
  rw [h]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hni : n-i ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _))
  have ha : ‖iteratedDeriv i (f p) t‖≤M₁ :=
    (hA' i p t ht).trans (Finset.single_le_sum (fun k _ => hA k) hi)
  have hb : ‖iteratedDeriv (n-i) (g p) t‖≤M₂ :=
    (hB' (n-i) p t ht).trans (Finset.single_le_sum (fun k _ => hB k) hni)
  calc
    _ ≤ (n.choose i:ℝ)*‖iteratedDeriv i (f p) t • iteratedDeriv (n-i) (g p) t‖ := norm_nsmul_le
    _ ≤ (n.choose i:ℝ)*(M₁*M₂) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (norm_smul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hM₁)
    _ = _ := by ring

/-- Transport uniform derivative bounds across actual equality
on a common open interval, with no global equality assumption. -/
theorem paperUniformDerivativeBound_congr_dot {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : P→ℝ→E) (I : Set ℝ) (hI : IsOpen I) (he : ∀ p t, t∈I → f p t=g p t)
    (h : paperUniformDerivativeBoundDot f I) :
    paperUniformDerivativeBoundDot g I := by
  intro n
  obtain ⟨M,hM,hN⟩ := h n
  refine ⟨M,hM,?_⟩
  intro p t ht
  have hEq : f p =ᶠ[𝓝 t] g p := Filter.Eventually.mono (hI.mem_nhds ht) (he p)
  rw [←hEq.iteratedDeriv_eq n]
  exact hN p t ht

theorem paperUniformDerivativeBound_radial_dot {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P→ℝ→E) (I : Set ℝ) (T : ℝ) (hT : ∀ t∈I, |t|≤T)
    (hf : ∀ p t, t∈I → ContDiffAt ℝ ∞ (f p) t)
    (hF : paperUniformDerivativeBoundDot f I) :
    paperUniformDerivativeBoundDot (fun p t => t • f p t) I := by
  have hId : paperUniformDerivativeBoundDot (fun (_ : P) (x : ℝ) => x) I := by
    intro n
    refine ⟨max T 1,le_trans zero_le_one (le_max_right _ _),?_⟩
    intro p t ht
    rw [iteratedDeriv_fun_id]
    by_cases hz : n=0
    · simp only [hz,ite_true,Real.norm_eq_abs]
      exact (hT t ht).trans (le_max_left _ _)
    · by_cases h1 : n=1
      · simp [h1]
      · simp only [hz,h1,ite_false,norm_zero]
        exact le_trans zero_le_one (le_max_right _ _)
  exact paperUniformDerivativeBound_smul_dot (fun _ : P => id) f I
    (fun _ _ _ => contDiffAt_id) hf hId hF

#print axioms paperUniformDerivativeBound_add_dot
#print axioms paperUniformDerivativeBound_smul_dot
#print axioms paperUniformDerivativeBound_congr_dot
#print axioms paperUniformDerivativeBound_radial_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperMatrixLeftBody_scaled_dot {d : ℕ} (Z : ℝ→Mat d)
    (s t : ℝ) (hZ : DifferentiableAt ℝ Z (s*t)) :
    paperMatrixLeftBodyDot (fun u => Z (s*u)) t=s • paperMatrixLeftBodyDot Z (s*t) := by
  have hin : HasDerivAt (fun u : ℝ => s*u) s t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul s
  have hd : HasDerivAt (fun u => Z (s*u)) (s • deriv Z (s*t)) t := hZ.hasDerivAt.scomp t hin
  unfold paperMatrixLeftBodyDot
  rw [hd.deriv,mul_smul_comm]

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ v : G,q (v:Mat d)=v)
include hq

/-- Actual normalized ordinary left body of an actual square
curve, not an arbitrary replacement of its coefficients. -/
theorem paperActualBasisLeftBody_square_dot (Z : ℝ→Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hU : IsUnit (Z t))
    (hD : paperMatrixLeftBodyDot Z t∈G) :
    paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot (fun s => Z s*Z s) t) =
      paperActualBasisAdjointDot G b q Z t
        (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z t)) +
          paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z t) := by
  rw [paperMatrixLeftBody_mul_dot Z Z t hZ.differentiableAt hZ.differentiableAt hU,map_add,
    paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot,
    paperBasisEmbedding_coordinate_mem_dot G b q hq _ hD,paperMatrixAdjoint_apply_dot]

/-- Actual normalized adjoint of a square curve is the square
of the actual normalized adjoint, whenever actual conjugation
preserves the true Lie subspace. -/
theorem paperActualBasisAdjoint_square_dot (Z : ℝ→Mat d) (t : ℝ)
    (hAd : ∀ v∈G, paperMatrixAdjointDot Z t v∈G) :
    paperActualBasisAdjointDot G b q (fun s => Z s*Z s) t =
      (paperActualBasisAdjointDot G b q Z t)*(paperActualBasisAdjointDot G b q Z t) := by
  ext a i
  change paperActualBasisAdjointDot G b q _ _ a i = paperActualBasisAdjointDot G b q Z t (paperActualBasisAdjointDot G b q Z t a) i
  simp only [paperActualBasisAdjointDot,paperBasisAdjointTransport_apply_dot]
  have hm : paperBasisAmbientEmbeddingDot G b a∈G := (b.equivFun.symm a).property
  rw [paperBasisEmbedding_coordinate_mem_dot G b q hq _ (hAd _ hm)]
  simp only [paperMatrixAdjoint_apply_dot,Matrix.mul_inv_rev]
  let v := paperBasisAmbientEmbeddingDot G b a
  have he : ((Z t)⁻¹*(Z t)⁻¹)*v*(Z t*Z t) = (Z t)⁻¹*((Z t)⁻¹*v*Z t)*Z t := by noncomm_ring
  rw [he]

/-- Uniform all derivative orders for the actual squared
curve's normalized ordinary left field and adjoint, from the
literal half curve and its proven actual chart invariance. -/
theorem paperUniformActualBasisSquare_derivatives_dot {P : Type*}
    (b : P→Module.Basis (Fin m) ℝ G) (Z : P→ℝ→Mat d) (I : Set ℝ) (hI : IsOpen I)
    (hLocal : ∀ p t, t∈I → AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t) ∧
      paperMatrixLeftBodyDot (Z p) t∈G)
    (hAd : ∀ p t, t∈I → ∀ v∈G,paperMatrixAdjointDot (Z p) t v∈G)
    (hVel : paperUniformDerivativeBoundDot
      (fun p t => paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)) I)
    (hAdj : paperUniformDerivativeBoundDot (fun p => paperActualBasisAdjointDot G (b p) q (Z p)) I) :
    paperUniformDerivativeBoundDot
      (fun p t => paperBasisAmbientCoordinateDot G (b p) q
        (paperMatrixLeftBodyDot (fun s => Z p s*Z p s) t)) I ∧
    paperUniformDerivativeBoundDot
      (fun p => paperActualBasisAdjointDot G (b p) q (fun s => Z p s*Z p s)) I := by
  let E := Fin m→ℝ
  let A := fun p => paperActualBasisAdjointDot G (b p) q (Z p)
  let ℓ := fun p t => paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)
  have hAs (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (A p) t :=
    (paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) t
      (hLocal p t ht).1 (hLocal p t ht).2.1).contDiffAt
  have hℓs (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (ℓ p) t :=
    (((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) t (hLocal p t ht).1 (hLocal p t ht).2.1)).contDiffAt
  let : IsBoundedSMul (E→L[ℝ] E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v => A.le_opNorm v)
  let : IsScalarTower ℝ (E→L[ℝ] E) E := ⟨fun _ _ _ => rfl⟩
  have hAction := paperUniformDerivativeBound_smul_dot A ℓ I hAs hℓs hAdj hVel
  have hActionSmooth (p : P) (t : ℝ) (ht : t∈I) :
      ContDiffAt ℝ ∞ (fun s => A p s • ℓ p s) t := (hAs p t ht).smul (hℓs p t ht)
  have hSum := paperUniformDerivativeBound_add_dot _ ℓ I hActionSmooth hℓs hAction hVel
  constructor
  · apply paperUniformDerivativeBound_congr_dot _ _ I hI _ hSum
    intro p t ht
    exact (paperActualBasisLeftBody_square_dot G (b p) q hq (Z p) t
      (hLocal p t ht).1 (hLocal p t ht).2.1 (hLocal p t ht).2.2).symm
  · have hMul := paperUniformDerivativeBound_smul_dot A A I hAs hAs hAdj hAdj
    apply paperUniformDerivativeBound_congr_dot _ _ I hI _ hMul
    intro p t ht
    exact (paperActualBasisAdjoint_square_dot G (b p) q hq (Z p) t (hAd p t ht)).symm

#print axioms paperMatrixLeftBody_scaled_dot
#print axioms paperActualBasisLeftBody_square_dot
#print axioms paperActualBasisAdjoint_square_dot
#print axioms paperUniformActualBasisSquare_derivatives_dot
end Flandrin.Graph
